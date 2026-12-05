//! Browser entry points for the Dragon's Breath Studio.
//!
//! Every function runs the real protocol code (`dragons-breath-core`, plus the condenser's TEE triad
//! verifier) compiled to `wasm32-unknown-unknown`. Results are returned through a shared `f64`
//! buffer: call a function, then read `out_len()` values starting at `out_ptr()`.

use std::collections::BTreeSet;
use std::sync::Mutex;

use dragons_breath_condenser::tee_triad::{fixtures::Rig, seed_private, Evidence, TriadError, Vendor};
use dragons_breath_core::column_fountain::Profile;
use dragons_breath_core::engine::{SprayConfig, SprayEngine};
use dragons_breath_core::field::{matmul, Mat, Xof};
use dragons_breath_core::positive_cryptanalysis::evaluate;
use dragons_breath_core::security::{Params, SecurityTier};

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
#[no_mangle]
pub extern "C" fn spray_run(k: u32, n_cols: u32, rows: u32, devices: u32, loss_pm: u32, byz_pm: u32, tier: u32, seed: u32) -> i32 {
    let (k, n_cols, rows, devices) = (k as usize, n_cols as usize, rows as usize, devices as usize);
    let tier = tier_of(tier);
    let cfg = SprayConfig {
        tier,
        devices,
        loss: loss_pm as f64 / 1000.0,
        byzantine: byz_pm as f64 / 1000.0,
        droplets: rows + 4,
        max_strip_bytes: usize::MAX,
        seed: seed as u64,
        ..SprayConfig::default()
    };
    let params = match Params::new(tier, k, rows, cfg.ramp_t) {
        Ok(p) => p,
        Err(_) => return -1,
    };
    let sd = seed.to_le_bytes();
    let mut x = Xof::new(&[b"studio", &sd]);
    let w = Mat::rand(k, n_cols, &mut x);
    let xin = Mat::rand(rows, k, &mut x);
    let want = matmul(&xin, &w);
    let mut eng = SprayEngine::new(cfg);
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
        TriadError::VendorCount { .. } => 7.0,
        TriadError::ReplayedNonce => 8.0,
    }
}

/// Verify a synthetic rival-silicon triad (SEV-SNP, TDX, Nitro quotes signed under local test keys)
/// under one of the scenarios: 0 honest, 1 SNP runs an unapproved binary, 2 TDX signature corrupted,
/// 3 a second SNP quote replaces the Nitro one, 4 TDX quote bound to a different session nonce.
/// `broken_mask` marks vendors assumed compromised (bit 0 SNP, 1 TDX, 2 Nitro) for the seed-privacy
/// verdict.
///
/// Output: `[snp_verdict, tdx_verdict, nitro_verdict, triad_verdict, seed_private]` with 0 = accepted
/// and otherwise an error code (1 parse, 2 bad signature, 3 unpinned root, 4 unpinned measurement,
/// 5 report-data mismatch, 6 duplicate shard key, 7 vendor count, 8 replayed nonce);
/// `seed_private` is 1/0, or -1 when the triad was rejected.
#[no_mangle]
pub extern "C" fn triad_verify(scenario: u32, broken_mask: u32) -> i32 {
    let rig = Rig::new();
    let nonce = [7u8; 32];
    let bins: [&[u8]; 3] = [b"condenser-image-snp", b"condenser-image-tdx", b"condenser-image-nitro"];
    let policy = rig.policy(nonce, bins);
    let mut offers = rig.offers(nonce, bins);
    match scenario {
        1 => offers[0] = rig.offers(nonce, [b"unapproved-image", bins[1], bins[2]]).remove(0),
        2 => {
            if let Evidence::Tdx(q) = &mut offers[1].evidence {
                let n = q.len();
                q[n - 3] ^= 0x55;
            }
        }
        3 => offers[2] = rig.offers(nonce, bins).remove(0),
        4 => offers[1] = rig.offers([9u8; 32], bins).remove(1),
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
