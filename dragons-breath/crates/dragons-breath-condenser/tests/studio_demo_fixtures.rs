//! Generator for the Studio's demo TDX evidence in `dragons-breath-wasm/src/demo_triad/`.
//!
//! The Studio embeds a synthetic TDX quote, a second one bound to another session nonce, and the
//! root that signs both. The signing keys are thrown away, so a change to what the verifier
//! requires of a TD report body (`tee_verify_core::synthetic::tdx_quote` follows it) means
//! minting all three again:
//!
//! ```text
//! cargo test -p dragons-breath-condenser --test studio_demo_fixtures -- --ignored
//! ```
//!
//! `dragons-breath-wasm`'s `studio_triad_scenarios_exercise_real_verifier` is the check that the
//! result still matches the constants in its `demo_triad` module.

use std::path::Path;

use dragons_breath_condenser::tee_triad::{report_data_binding, sha384, Vendor};
use tee_verify_core::synthetic;

/// `demo_triad::NONCE` and `demo_triad::K_TDX` in `dragons-breath-wasm/src/lib.rs`.
const NONCE: [u8; 32] = [7u8; 32];
const K_TDX: [u8; 32] = [0xB2u8; 32];
/// Any nonce but [`NONCE`]: scenario 4 presents a quote bound to another session.
const STALE_NONCE: [u8; 32] = [8u8; 32];

#[test]
#[ignore = "rewrites dragons-breath-wasm/src/demo_triad/tdx_{root.der,quote.bin,stale_nonce_quote.bin}"]
fn regenerate_studio_demo_tdx_fixtures() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../dragons-breath-wasm/src/demo_triad");
    let pki = synthetic::vendor_pki(Vendor::IntelTdx, "studio-demo-tdx");
    let measurement = sha384(b"condenser-image-tdx");
    let quote =
        |nonce: &[u8; 32]| synthetic::tdx_quote(&pki, measurement, report_data_binding(nonce, &K_TDX));
    std::fs::write(dir.join("tdx_root.der"), &pki.root).unwrap();
    std::fs::write(dir.join("tdx_quote.bin"), quote(&NONCE)).unwrap();
    std::fs::write(dir.join("tdx_stale_nonce_quote.bin"), quote(&STALE_NONCE)).unwrap();
}
