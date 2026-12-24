//! Browser entry points for the Dragon's Breath Studio.
//!
//! Every function runs the real protocol code (`dragons-breath-core`, plus the condenser's TEE triad
//! verifier) compiled to `wasm32-unknown-unknown`. Results are returned through a shared `f64`
//! buffer: call a function, then read `out_len()` values starting at `out_ptr()`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

use dragons_breath_condenser::tee_triad::{
    fold_tdx_measurement, seed_private, sha384, EnclaveOffer, Evidence, TriadError, TriadPolicy, TrustAnchors, Vendor,
    VerifyPolicy, VerifyTime,
};
use dragons_breath_core::column_fountain::Profile;
use dragons_breath_core::positive_cryptanalysis::evaluate;
#[cfg(feature = "sim-test-seeds")]
use dragons_breath_core::security::Params;
use dragons_breath_core::security::SecurityTier;

// The Studio artifact exists to serve `spray_run`, which needs the seeded constructors that only
// `sim-test-seeds` compiles into `dragons-breath-core`. Refuse a wasm32 build that forgot the
// feature instead of shipping a module without the export.
#[cfg(all(target_arch = "wasm32", not(feature = "sim-test-seeds")))]
compile_error!("dragons-breath-wasm: build the Studio artifact with `--features sim-test-seeds`");

// The seeded `SprayConfig` constructors exist only under `sim-test-seeds` (see `spray_run`).
#[cfg(feature = "sim-test-seeds")]
use dragons_breath_core::engine::{SprayConfig, SprayEngine};
#[cfg(feature = "sim-test-seeds")]
use dragons_breath_core::field::{matmul, Mat, Xof};

#[cfg(target_arch = "wasm32")]
fn no_entropy(_: &mut [u8]) -> Result<(), getrandom::Error> {
    Err(getrandom::Error::UNSUPPORTED)
}
#[cfg(target_arch = "wasm32")]
getrandom::register_custom_getrandom!(no_entropy);

static OUT: Mutex<Vec<f64>> = Mutex::new(Vec::new());

fn publish(v: Vec<f64>) {
    *OUT.lock().unwrap() = v;
}

#[no_mangle]
pub extern "C" fn out_ptr() -> *const f64 {
    OUT.lock().unwrap().as_ptr()
}

#[no_mangle]
pub extern "C" fn out_len() -> usize {
    OUT.lock().unwrap().len()
}

fn tier_of(t: u32) -> SecurityTier {
    match t {
        0 => SecurityTier::Everyday80,
        1 => SecurityTier::Standard128,
        _ => SecurityTier::TestFast,
    }
}

/// Run one sprayed product `X W` (`rows x k` times `k x n_cols`, random from `seed`) over `devices`
/// simulated devices and compare it with the clear product. Returns 0 on a byte-exact match, 1 on a
/// mismatch, negative on a protocol or parameter error.
///
/// Output: `[equal, strips, coded_strip_bytes, upload_bytes, signed_return_bytes, clear_return_bytes,
/// slash_certs, honest_blamed, droplets_ok, spark_rejected, droplets_failed, noise_weight,
/// isd_pq_bits, isd_classical_bits, devices, state_0 .. state_{devices-1}]`, with device states
/// 0 honest, 1 silent, 2 poisoner, 3 silent poisoner.
///
/// Compiled only with `--features sim-test-seeds`: the demo seeds `SprayConfig` through the
/// deterministic test constructors, which exist only under the feature it forwards to
/// `dragons-breath-core`.
#[cfg(feature = "sim-test-seeds")]
#[no_mangle]
pub extern "C" fn spray_run(k: u32, n_cols: u32, rows: u32, devices: u32, loss_pm: u32, byz_pm: u32, tier: u32, seed: u32) -> i32 {
    let (k, n_cols, rows, devices) = (k as usize, n_cols as usize, rows as usize, devices as usize);
    let tier = tier_of(tier);
    let mut cfg = SprayConfig::with_test_seed_u64(seed as u64);
    cfg.tier = tier;
    cfg.devices = devices;
    cfg.loss = loss_pm as f64 / 1000.0;
    cfg.byzantine = byz_pm as f64 / 1000.0;
    cfg.droplets = rows + 4;
    cfg.max_strip_bytes = usize::MAX;
    let params = match Params::new(tier, k, rows, cfg.ramp_t) {
        Ok(p) => p,
        Err(_) => return -1,
    };
    let sd = seed.to_le_bytes();
    let mut x = Xof::new(&[b"studio", &sd]);
    let w = Mat::rand(k, n_cols, &mut x);
    let xin = Mat::rand(rows, k, &mut x);
    let want = matmul(&xin, &w);
    let mut eng = SprayEngine::new_simulated(cfg);
    let got = match eng.product(1, || w.clone(), &xin) {
        Ok(g) => g,
        Err(_) => return -2,
    };
    let st = &eng.stats;
    let isd = params.isd();
    let mut v = vec![
        (got == want) as u8 as f64,
        0.0,
        st.max_strip_bytes as f64,
        st.upload_bytes as f64,
        st.return_bytes as f64,
        st.clear_response_bytes as f64,
        st.slash_certs as f64,
        st.honest_blamed as f64,
        st.droplets_ok as f64,
        st.spark_rejected as f64,
        st.droplets_failed as f64,
        params.noise_weight as f64,
        isd.pq_bits,
        isd.classical_bits,
        devices as f64,
    ];
    v[1] = eng.strips(1, rows).unwrap_or(0) as f64;
    v.extend(eng.device_states(1, rows).into_iter().map(f64::from));
    publish(v);
    if got == want { 0 } else { 1 }
}

/// Positive-cryptanalysis row for `tier` at inner dimension `k`.
///
/// Output: `[noise_weight, rep, code_len, isd_pq, isd_classical, gv_floor, witness_weight, consistent,
/// zero_advantage_degree, bias_at_witness_log2, n_ldlr, (degree, log2_ldlr_sq)...]`.
#[no_mangle]
pub extern "C" fn posture(tier: u32, k: u32, trials: u32) -> i32 {
    match evaluate(tier_of(tier), k as usize, trials as usize) {
        Err(_) => -1,
        Ok(r) => {
            let mut v = vec![
                r.noise_weight as f64,
                r.rep as f64,
                r.code_len as f64,
                r.isd_pq_bits,
                r.isd_classical_bits,
                r.gv_floor as f64,
                r.witness_weight as f64,
                r.consistent as u8 as f64,
                r.zero_advantage_degree as f64,
                r.bias_at_witness_log2,
                r.ldlr.len() as f64,
            ];
            for (d, l) in &r.ldlr {
                v.push(*d as f64);
                v.push(*l);
            }
            publish(v);
            0
        }
    }
}

/// Memory and wire figures for the output-column strip mode and the inner-K sub-shard mode of a
/// `k x n_cols` weight with `b` strips (or `b` inner slices), ramp `t`, `n` devices, `e` errors.
///
/// Output: strip `[weight_bytes, needed, answer_cols, upload_offered, return_offered, return_needed]`
/// followed by the same six values for inner-K.
#[no_mangle]
pub extern "C" fn bandwidth(k: u32, n_cols: u32, b: u32, t: u32, n: u32, e: u32) -> i32 {
    let p = Profile { k: k as usize, n_cols: n_cols as usize, b: b as usize, t: t as usize, n: n as usize, e: e as usize };
    let mut v = Vec::new();
    for m in [p.strip(), p.inner_k()] {
        v.extend([m.weight_bytes as f64, m.needed as f64, m.answer_cols as f64, m.upload_offered, m.return_offered, m.return_needed]);
    }
    publish(v);
    0
}

fn code(e: &TriadError) -> f64 {
    match e {
        TriadError::Parse(_) => 1.0,
        TriadError::BadSignature(_) => 2.0,
        TriadError::UnpinnedRoot(_) => 3.0,
        TriadError::UnpinnedMeasurement(_) => 4.0,
        TriadError::ReportDataMismatch(_) => 5.0,
        TriadError::DuplicateShardKey => 6.0,
        TriadError::VendorCount { .. }
        | TriadError::EnclaveCount { .. }
        | TriadError::VendorConcentration { .. } => 7.0,
        TriadError::ReplayedNonce => 8.0,
        TriadError::Policy { .. }
        | TriadError::TcbBelowPolicy(_)
        | TriadError::Revoked(_)
        | TriadError::InvalidQuorumSpec(_)
        | TriadError::ShareCountMismatch { .. }
        | TriadError::ThresholdNotMet { .. }
        | TriadError::DuplicateShareIndex(_) => 9.0,
    }
}

/// Public demo quotes and public demo roots for the browser Studio interactive scenarios
/// (no private keys embedded; verified through the real `tee-verify-core` X.509/COSE/DCAP engine).
mod demo_triad {
    pub const NOW: i64 = 1_800_000_000;
    pub const NONCE: [u8; 32] = [7u8; 32];
    pub const K_SNP: [u8; 32] = [0xA1u8; 32];
    pub const K_TDX: [u8; 32] = [0xB2u8; 32];
    pub const K_NITRO: [u8; 32] = [0xC3u8; 32];
    pub const K_SNP2: [u8; 32] = [0xD4u8; 32];

    pub const SNP_ROOT: &[u8] = include_bytes!("demo_triad/snp_root.der");
    pub const SNP_ASK: &[u8] = include_bytes!("demo_triad/snp_ask.der");
    pub const SNP_VCEK: &[u8] = include_bytes!("demo_triad/snp_vcek.der");
    pub const TDX_ROOT: &[u8] = include_bytes!("demo_triad/tdx_root.der");
    pub const NITRO_ROOT: &[u8] = include_bytes!("demo_triad/nitro_root.der");

    pub const SNP_REPORT: &[u8] = include_bytes!("demo_triad/snp_report.bin");
    pub const SNP_UNAPPROVED_REPORT: &[u8] = include_bytes!("demo_triad/snp_unapproved_report.bin");
    pub const SNP_SECOND_REPORT: &[u8] = include_bytes!("demo_triad/snp_second_report.bin");
    pub const TDX_QUOTE: &[u8] = include_bytes!("demo_triad/tdx_quote.bin");
    pub const TDX_STALE_NONCE_QUOTE: &[u8] = include_bytes!("demo_triad/tdx_stale_nonce_quote.bin");
    pub const NITRO_DOC: &[u8] = include_bytes!("demo_triad/nitro_doc.bin");
}

/// Verify a rival-silicon triad (SEV-SNP, TDX, Nitro quotes verified via `tee-verify-core` X.509
/// chains) under one of the scenarios: 0 honest, 1 SNP runs an unapproved binary, 2 TDX signature
/// corrupted, 3 a second SNP quote replaces the Nitro one, 4 TDX quote bound to a different
/// session nonce. `broken_mask` marks vendors assumed compromised (bit 0 SNP, 1 TDX, 2 Nitro) for
/// the seed-privacy verdict.
///
/// Output: `[snp_verdict, tdx_verdict, nitro_verdict, triad_verdict, seed_private]` with 0 = accepted
/// and otherwise an error code (1 parse, 2 bad signature, 3 unpinned root, 4 unpinned measurement,
/// 5 report-data mismatch, 6 duplicate shard key, 7 vendor count, 8 replayed nonce, 9 policy/tcb);
/// `seed_private` is 1/0, or -1 when the triad was rejected.
#[no_mangle]
pub extern "C" fn triad_verify(scenario: u32, broken_mask: u32) -> i32 {
    let mut anchors = TrustAnchors::default();
    anchors.insert(Vendor::AmdSevSnp, demo_triad::SNP_ROOT.to_vec());
    anchors.insert(Vendor::IntelTdx, demo_triad::TDX_ROOT.to_vec());
    anchors.insert(Vendor::AwsNitro, demo_triad::NITRO_ROOT.to_vec());

    let mut allowed = BTreeMap::new();
    allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(b"condenser-image-snp")]));
    allowed.insert(Vendor::IntelTdx, BTreeSet::from([fold_tdx_measurement(&sha384(b"condenser-image-tdx"), &[0; 48], &[0; 48], &[0; 48])]));
    allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(b"condenser-image-nitro")]));

    let policy = TriadPolicy {
        anchors,
        verify_policy: VerifyPolicy::chain_only_offline(),
        time: VerifyTime::at(demo_triad::NOW),
        allowed_measurements: allowed,
        session_nonce: demo_triad::NONCE,
    };

    let snp_ev = |report: &[u8]| Evidence::SevSnp {
        report: report.to_vec(),
        vcek: demo_triad::SNP_VCEK.to_vec(),
        ask: demo_triad::SNP_ASK.to_vec(),
        ark: demo_triad::SNP_ROOT.to_vec(),
    };

    let mut offers = vec![
        EnclaveOffer {
            evidence: snp_ev(demo_triad::SNP_REPORT),
            shard_pubkey: demo_triad::K_SNP,
        },
        EnclaveOffer {
            evidence: Evidence::Tdx(demo_triad::TDX_QUOTE.to_vec()),
            shard_pubkey: demo_triad::K_TDX,
        },
        EnclaveOffer {
            evidence: Evidence::Nitro(demo_triad::NITRO_DOC.to_vec()),
            shard_pubkey: demo_triad::K_NITRO,
        },
    ];
    match scenario {
        1 => {
            offers[0].evidence = snp_ev(demo_triad::SNP_UNAPPROVED_REPORT);
        }
        2 => {
            if let Evidence::Tdx(q) = &mut offers[1].evidence {
                // Corrupt MRTD inside the signed TD report body -> fails quote signature.
                q[48 + 136] ^= 0x55;
            }
        }
        3 => {
            offers[2] = EnclaveOffer {
                evidence: snp_ev(demo_triad::SNP_SECOND_REPORT),
                shard_pubkey: demo_triad::K_SNP2,
            };
        }
        4 => {
            offers[1].evidence = Evidence::Tdx(demo_triad::TDX_STALE_NONCE_QUOTE.to_vec());
        }
        _ => {}
    }
    let mut v: Vec<f64> = offers
        .iter()
        .map(|o| match policy.verify_offer(o) {
            Ok(_) => 0.0,
            Err(e) => code(&e),
        })
        .collect();
    // scenario 3 reports the replaced slot as a second SNP quote, so the vendor count fails
    match policy.verify_triad(&offers) {
        Ok(envs) => {
            v.push(0.0);
            let broken: BTreeSet<Vendor> = [(1u32, Vendor::AmdSevSnp), (2, Vendor::IntelTdx), (4, Vendor::AwsNitro)]
                .into_iter()
                .filter(|(bit, _)| broken_mask & bit != 0)
                .map(|(_, vd)| vd)
                .collect();
            v.push(seed_private(&envs, &broken) as u8 as f64);
        }
        Err(e) => {
            v.push(code(&e));
            v.push(-1.0);
        }
    }
    publish(v);
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdicts(scenario: u32, broken_mask: u32) -> Vec<f64> {
        assert_eq!(triad_verify(scenario, broken_mask), 0);
        OUT.lock().unwrap().clone()
    }

    #[test]
    fn studio_triad_scenarios_exercise_real_verifier() {
        assert_eq!(verdicts(0, 0b011), vec![0.0, 0.0, 0.0, 0.0, 1.0]);
        assert_eq!(verdicts(0, 0b111), vec![0.0, 0.0, 0.0, 0.0, 0.0]);
        assert_eq!(verdicts(1, 0), vec![4.0, 0.0, 0.0, 4.0, -1.0]);
        assert_eq!(verdicts(2, 0), vec![0.0, 2.0, 0.0, 2.0, -1.0]);
        assert_eq!(verdicts(3, 0), vec![0.0, 0.0, 0.0, 7.0, -1.0]);
        assert_eq!(verdicts(4, 0), vec![0.0, 5.0, 0.0, 5.0, -1.0]);
    }
}
