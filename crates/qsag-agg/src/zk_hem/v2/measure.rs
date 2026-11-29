//! Measurements of zk-Hem v2, and the pin that keeps prover optimisations from changing a
//! proof byte.
//!
//! One case per process, so that the peak resident set belongs to it:
//!
//! ```sh
//! QSAG_V2_CASE=s20 cargo test --release -p qsag-agg --lib -- \
//!   zk_hem::v2::measure::measure_case --ignored --nocapture --exact
//! ```
//!
//! Cases: `s17`, `s20`, `s22` (synthetic, `2^n` rows, one fresh variable per row), `f82k`
//! (`2^17` rows, 82,000 variables), `bip32` (`2^21` rows, 1,088,721 variables),
//! `multisig`. The credential benchmark is `qsag_cred::presentation::tests::bench_blind_vc_presentation`.
//! Optional `QSAG_V2_PROTO=turboshake|cshake|rate-half|turboshake-rate-half` selects the hash profile (default
//! `CshakeJohnson400`). `QSAG_PROFILE=1` adds the phase lines of `crate::profile`.

use alloc::string::String;
use alloc::vec::Vec;

use super::bounds;
use super::params::{Profile, ShapeSize};
use super::protocol::{self as v2, ZkHemV2Proof, layout_for_profile};
use crate::field::Goldilocks;
use crate::sponge::cshake256_32;
use crate::zk_hem::multisig::{MultisigParams, MultisigRelation, MultisigSigner, Policy};
use crate::zk_hem::relation::{ConstraintSystem, Lc, Shape};

type F = Goldilocks;

const SEED: [u8; 32] = [0x5A; 32];
const RESERVED_ROWS: usize = 24;
const FIXED_VARS: usize = 18;

fn f(x: u64) -> F {
    F::from_u64_reduced(x)
}

fn synthetic(fresh: usize, checks: usize) -> ConstraintSystem {
    let mut cs = ConstraintSystem::new();
    let mut older: Lc = cs.public_input(f(3)).into();
    let mut newer: Lc = cs.public_input(f(5)).into();
    let mut products: Vec<(Lc, Lc, Lc)> = Vec::new();
    for i in 0..fresh {
        let a = Lc::combine(&[(F::ONE, &newer), (f(3), &older)]).plus_const(f(i as u64 + 1));
        let next: Lc = if i % 4 == 3 {
            let y: Lc = cs.mul(&a, &older).into();
            if products.len() < 64 {
                products.push((a, older.clone(), y.clone()));
            }
            y
        } else {
            cs.sbox7(&a).into()
        };
        older = core::mem::replace(&mut newer, next);
    }
    for i in 0..checks {
        let (a, b, c) = products[i % products.len()].clone();
        cs.enforce_mul(a, b, c);
    }
    cs
}

fn synthetic_sized(log_rows: usize, num_vars: usize) -> ConstraintSystem {
    let rows = (1usize << log_rows) - RESERVED_ROWS;
    let fresh = (num_vars - FIXED_VARS).min(rows);
    synthetic(fresh, rows - fresh)
}

struct Case {
    shape: Shape,
    assignment: Vec<F>,
    statement: Vec<u8>,
}

fn multisig_case() -> Case {
    use crate::sig::{AggSigProfile, ValidatorKeypair};
    const MESSAGE: [u8; 32] = *b"qsag private policy multisig msg";
    let params = MultisigParams {
        capacity: 4,
        depth: 10,
    };
    let rel = MultisigRelation::new(params).unwrap();
    let mut keys: Vec<ValidatorKeypair> = (0..params.capacity as u32 + 3)
        .map(|i| ValidatorKeypair::keygen_deterministic(AggSigProfile::JortsPoseidon2, &[9; 32], i))
        .collect();
    let policy = Policy::new(keys.iter().map(|k| k.pk).collect(), 2, params.depth).unwrap();
    let signers: Vec<MultisigSigner> = [0usize, 2]
        .into_iter()
        .map(|i| MultisigSigner {
            member_index: i,
            signature: keys[i]
                .sign_stateful_for_unit_test(&MESSAGE, (i % 3) as u32)
                .unwrap(),
        })
        .collect();
    Case {
        assignment: rel.assignment(&policy, &MESSAGE, &signers).unwrap(),
        statement: rel.statement_bytes(),
        shape: rel.shape().clone(),
    }
}

fn case(name: &str) -> Case {
    let close = |cs: ConstraintSystem| {
        let (shape, assignment) = cs.finish_v2();
        Case {
            shape,
            assignment,
            statement: b"zk-Hem measurement".to_vec(),
        }
    };
    match name {
        "pin" => close(synthetic_sized(15, 1 << 15)),
        "s17" => close(synthetic_sized(17, 1 << 17)),
        "s20" => close(synthetic_sized(20, 1 << 20)),
        "s22" => close(synthetic_sized(22, 1 << 22)),
        "f82k" => close(synthetic_sized(17, 82_000)),
        "bip32" => close(synthetic_sized(21, 1_088_721)),
        "multisig" => multisig_case(),
        other => panic!("unknown QSAG_V2_CASE {other}"),
    }
}

fn hex(bytes: &[u8]) -> String {
    use core::fmt::Write as _;
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

fn proof_digest(bytes: &[u8]) -> String {
    hex(&cshake256_32(b"QSAG.ZKHEM.MEASURE/v1", bytes))
}

fn peak_mib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .unwrap_or_default()
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .and_then(|rest| rest.split_whitespace().next())
        .and_then(|kib| kib.parse::<u64>().ok())
        .map_or(0, |kib| kib / 1024)
}

fn reset_peak() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

struct Measured {
    log_cells: usize,
    prove_s: f64,
    verify_s: f64,
    bytes: Vec<u8>,
    prove_peak: u64,
    verify_peak: u64,
}

fn median3(mut run: impl FnMut() -> f64) -> f64 {
    let mut times = [run(), run(), run()];
    times.sort_by(f64::total_cmp);
    times[1]
}

fn measure_v2(case: Case, profile: Profile) -> Measured {
    let Case {
        shape,
        assignment,
        statement,
    } = case;
    let public = assignment[1..=shape.num_public].to_vec();
    reset_peak();
    let t = std::time::Instant::now();
    let proof = v2::prove(&shape, assignment, &statement, profile, &SEED).unwrap();
    let prove_s = t.elapsed().as_secs_f64();
    let prove_peak = peak_mib();
    let bytes = proof.to_bytes();
    drop(proof);
    reset_peak();
    let verify_s = median3(|| {
        let t = std::time::Instant::now();
        let decoded = ZkHemV2Proof::from_bytes(&bytes, &shape).unwrap();
        assert!(v2::verify(&shape, &public, &statement, profile, &decoded));
        t.elapsed().as_secs_f64()
    });
    Measured {
        log_cells: layout_for_profile(&shape, profile).unwrap().log_cells,
        prove_s,
        verify_s,
        bytes,
        prove_peak,
        verify_peak: peak_mib(),
    }
}

#[test]
#[ignore = "measurement: QSAG_V2_CASE, optional QSAG_V2_PROTO; run with --ignored --nocapture"]
fn measure_case() {
    let name = std::env::var("QSAG_V2_CASE").expect("QSAG_V2_CASE");
    let proto = std::env::var("QSAG_V2_PROTO").unwrap_or_else(|_| String::from("v2"));
    let profile = match proto.as_str() {
        "v2" | "cshake" => Profile::CshakeJohnson400,
        "rate-half" => Profile::CshakeRateHalf400,
        "turboshake-rate-half" => Profile::TurboShakeRateHalf400,
        "turboshake" => Profile::TurboShakeJohnson400,
        other => panic!("unknown QSAG_V2_PROTO {other}"),
    };
    let t = std::time::Instant::now();
    let case = case(&name);
    let setup_s = t.elapsed().as_secs_f64();
    let shape = &case.shape;
    let (log_rows, num_vars, num_sbox) = (shape.log_rows, shape.num_vars, shape.num_sbox);
    let nnz = shape.a.nnz() + shape.b.nnz() + shape.c.nnz();
    let size = ShapeSize {
        log_rows,
        num_vars,
        num_public: shape.num_public,
    };
    let model = bounds::report(profile, size).unwrap().proof_bytes;
    let setup_peak = peak_mib();
    let m = measure_v2(case, profile);
    assert!(m.bytes.len() <= model, "proof longer than the bound");
    std::println!(
        "ZKHEM_MEASURE case={name} proto={proto} rows=2^{log_rows} sbox_rows={num_sbox} \
         vars={num_vars} nnz={nnz} cells=2^{} prove_s={:.3} verify_s={:.4} proof_bytes={} \
         proof_kib={:.1} model_bytes={model} prove_peak_mib={} verify_peak_mib={} \
         setup_s={setup_s:.2} setup_peak_mib={setup_peak} workers={} proof_digest={}",
        m.log_cells,
        m.prove_s,
        m.verify_s,
        m.bytes.len(),
        m.bytes.len() as f64 / 1024.0,
        m.prove_peak,
        m.verify_peak,
        crate::parallel_workers(),
        proof_digest(&m.bytes),
    );
}

#[test]
fn proof_bytes_are_pinned() {
    let digest = |profile: Profile, workers: usize| {
        let Case {
            shape,
            assignment,
            statement,
        } = case("pin");
        let proof = crate::with_worker_limit(workers, || {
            v2::prove(&shape, assignment, &statement, profile, &SEED).unwrap()
        });
        let bytes = proof.to_bytes();
        let max_bytes = bounds::max_proof_bytes(profile, &shape).unwrap();
        assert!(bytes.len() <= max_bytes);
        (bytes.len(), proof_digest(&bytes))
    };
    let cshake = digest(Profile::CshakeJohnson400, usize::MAX);
    let turbo = digest(Profile::TurboShakeJohnson400, usize::MAX);
    assert_eq!(cshake.0, 264_204);
    assert_eq!(
        cshake.1,
        "5ad8fdc4ef477f284f44e5cd8448bd0b963600888c5b26c086b21ae7ad596bd1"
    );
    assert_eq!(turbo.0, 264_254);
    assert_eq!(
        turbo.1,
        "ee6b8aa888c11bed162a79d24e079e638e806c6ecb239664c1629697529f168d"
    );
    // Worker-count invariance: 1, 3, and max workers produce byte-for-byte identical proofs.
    assert_eq!(digest(Profile::CshakeJohnson400, 1), cshake);
    assert_eq!(digest(Profile::CshakeJohnson400, 3), cshake);
    assert_eq!(digest(Profile::TurboShakeJohnson400, 1), turbo);
}

/// Median of three paired, single-worker measurements of the two CPU encoders.
#[test]
#[ignore = "Stage-0 LDE timing"]
fn rate_half_lde_timing() {
    use super::{field5::Fp5, pcs};
    use std::{hint::black_box, time::Instant};

    let l = 20;
    let coeffs: Vec<_> = (0..1 << l).map(|i| f(i as u64 + 1)).collect();
    let s = Profile::default().schedule(l).unwrap().stages[0].step_vars;
    let mask: Vec<_> = (0..pcs::mask_len(l, s))
        .map(|i| Fp5(core::array::from_fn(|j| f((5 * i + j + 1) as u64))))
        .collect();
    crate::with_worker_limit(1, || {
        let mut samples = [[0u128; 3]; 2];
        for run in 0..4 {
            for offset in 0..2 {
                let i = (run + offset) % 2;
                let log_domain = l + 2 - i;
                let start = Instant::now();
                let z = pcs::encode_base(&coeffs, log_domain);
                let r = pcs::encode_ext_folded(&mask, log_domain, s);
                black_box((&z, &r));
                let micros = start.elapsed().as_micros();
                if run > 0 {
                    samples[i][run - 1] = micros;
                }
            }
        }
        for (i, times) in samples.iter_mut().enumerate() {
            times.sort_unstable();
            std::println!("log_cells={l} blowup={} median_us={}", 4 >> i, times[1]);
        }
    });
}

/// The real rate-half prover and verifier at the Stage-0 query budgets of the deployed profile
/// (644), the `[CWYZ26]` Johnson regime and the BEEP DEEP-list regime. The DEEP-list proof here
/// omits its DEEP rounds (`2 m` extension elements per fold, not in the v2 transcript), so the
/// timing isolates the query count. Verification is single-worker and interleaved across the
/// three budgets; the line reports the median of nine runs.
///
/// ```sh
/// QSAG_V2_CASE=s17 cargo test --release -p qsag-agg --lib -- \
///   zk_hem::v2::measure::rate_half_regime_verify_timing --ignored --nocapture --exact
/// ```
#[test]
#[ignore = "measurement: verifier time at the bounds::Regime Stage-0 budgets"]
fn rate_half_regime_verify_timing() {
    use super::bounds::{Regime, stage0_regime};
    use super::params::{RATE_HALF_STAGE0_QUERIES, with_rate_half_stage0_queries};
    let name = std::env::var("QSAG_V2_CASE").unwrap_or_else(|_| String::from("s17"));
    let profile = Profile::CshakeRateHalf400;
    let lc = layout_for_profile(&case(&name).shape, profile)
        .unwrap()
        .log_cells;
    let budgets = [
        ("deployed", RATE_HALF_STAGE0_QUERIES),
        (
            "johnson",
            stage0_regime(Regime::Johnson, 2, lc).unwrap().queries,
        ),
        (
            "deep_list",
            stage0_regime(Regime::DeepList, 2, lc).unwrap().queries,
        ),
    ];
    let proofs: Vec<_> = budgets
        .iter()
        .map(|&(_, queries)| {
            with_rate_half_stage0_queries(queries, || {
                let Case {
                    shape,
                    assignment,
                    statement,
                } = case(&name);
                assert_eq!(layout_for_profile(&shape, profile).unwrap().log_cells, lc);
                let public = assignment[1..=shape.num_public].to_vec();
                let proof = v2::prove(&shape, assignment, &statement, profile, &SEED).unwrap();
                (shape, public, statement, proof.to_bytes())
            })
        })
        .collect();
    let mut times = [[0f64; 9]; 3];
    crate::with_worker_limit(1, || {
        for run in 0..10 {
            for k in 0..3 {
                let i = (k + run) % 3;
                let (shape, public, statement, bytes) = &proofs[i];
                with_rate_half_stage0_queries(budgets[i].1, || {
                    let t = std::time::Instant::now();
                    let decoded = ZkHemV2Proof::from_bytes(bytes, shape).unwrap();
                    assert!(v2::verify(shape, public, statement, profile, &decoded));
                    if run > 0 {
                        times[i][run - 1] = t.elapsed().as_secs_f64();
                    }
                });
            }
        }
    });
    for (i, (label, queries)) in budgets.iter().enumerate() {
        times[i].sort_by(f64::total_cmp);
        std::println!(
            "RATE_HALF_REGIME case={name} regime={label} cells=2^{lc} stage0_queries={queries} \
             verify_median_s={:.5} verify_min_s={:.5} proof_bytes={}",
            times[i][4],
            times[i][0],
            proofs[i].3.len(),
        );
    }
}
