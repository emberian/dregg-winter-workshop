//! Byte-identity and end-to-end `ZkSlab` verification gate for the Lean-emitted `K = 4`
//! multi-asset conservation kernel (`PanZk.Layerless.WprgEmit.conservationKernelWprg`).
//!
//! Zero Rust constraint-builder mirror: this test embeds the exact `28,246 B` binary emitted by
//! Lean 4 (`panzk/crates/panzk-zkvm/artifacts/conservation_k4.wprog`), pins its SHA-256, decodes
//! it through `WordCircuitBundle::from_lean_wprg_bytes` and `WordSystem::from_bytes`, solves
//! traces purely from the decoded rows, and proves/verifies honest and adversarial turns directly
//! on `ZkSlabProver` / `ZkSlabVerifier`.

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::hidden::Coprocessor;
use dsig_slab::layout::Layout;
use dsig_slab::wiring::Wiring;
use dsig_slab::word_ops::{WordAndCo, WordCircuitBundle, WordSystem};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};

/// Exact `WPRG` v1 bytes emitted by Lean (`PanZk.Layerless.WprgEmit.conservationKernelWprg`).
const CONSERVATION_K4_WPROG: &[u8] =
    include_bytes!("../../../../panzk/crates/panzk-zkvm/artifacts/conservation_k4.wprog");

/// Expected SHA-256 of `PanZk.Layerless.WprgEmit.conservationKernelWprg` (`28,246 B`).
const EXPECTED_SHA256: &str =
    "d80cb7cbe89e8875738aeab4cf136c5ea129495c235aab2e92f070d1ef650fef";

const PROTOCOL: &[u8] = b"dsig-slab/conservation-k4-byte-identity/v1";

fn hex_lower(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Generic causal bit-by-bit row solver for any `mul_rows`-free `WordCircuitBundle` emitted by
/// `PanZk.Zkvm.WordCompile.compileWordRegion`.
///
/// Every compiled row `r` defines word `input_words + r` causally from bit 0 to bit 63, where the
/// newly defined word appears unshifted once in `c` and at most left-shifted by 1 in `a, b, c`.
/// This solves witness words strictly from the Lean-emitted constraint rows with zero mirrored
/// circuit builder in Rust.
fn solve_causal_wprg_witness(bundle: &WordCircuitBundle, inputs: &[u64; 25]) -> Vec<u64> {
    assert_eq!(bundle.input_words, inputs.len());
    assert!(bundle.mul_rows.is_empty());
    let sys = &bundle.and_system;
    assert_eq!(bundle.num_words(), bundle.input_words + sys.num_rows());

    let mut w = vec![0u64; bundle.num_words()];
    w[..inputs.len()].copy_from_slice(inputs);

    for row in 0..sys.num_rows() {
        let target_word = bundle.input_words + row;
        let mut val = 0u64;
        for bit in 0..64 {
            w[target_word] = val;
            let [a, b, c] = sys.eval_row(row, &w);
            if (((a & b) ^ c) >> bit) & 1 != 0 {
                val |= 1u64 << bit;
            }
        }
        w[target_word] = val;
        let [a, b, c] = sys.eval_row(row, &w);
        assert_eq!((a & b) ^ c, 0, "causal solve failed at row {row}");
    }
    assert!(bundle.eval_check(&w), "solved witness must satisfy decoded Lean WPRG circuit");
    w
}

/// Build the public wiring pinning the 25 input words and requiring output verdict word `== 1`.
fn build_conservation_wiring(
    layout: &Layout,
    co: &WordAndCo<'_>,
    bundle: &WordCircuitBundle,
    inputs: &[u64; 25],
) -> Wiring {
    let mut wiring = Wiring::default();
    for (idx, &val) in inputs.iter().enumerate() {
        wiring.fix_word(co.bit_position(layout, idx, 0), val, 64);
    }
    wiring.fix_word(co.bit_position(layout, bundle.output_offset + 4, 0), 1, 64);
    wiring
}

fn run_zk_slab_roundtrip(
    bundle: &WordCircuitBundle,
    inputs: &[u64; 25],
    witness: &[u64],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(), String> {
    let sys = &bundle.and_system;
    let layout = Layout::new(&[("cons", WordAndCo::segment_vars(sys))]).map_err(|e| format!("layout: {e:?}"))?;
    let co = WordAndCo::new(&layout, "cons", sys).map_err(|e| format!("word co: {e:?}"))?;
    let wiring = build_conservation_wiring(&layout, &co, bundle, inputs);

    let mut rng = XofRng::from_seed(seed);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, witness, &mut data);

    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    let mut stmt = Vec::with_capacity(32 + 25 * 8);
    stmt.extend_from_slice(&sha256(CONSERVATION_K4_WPROG));
    for &x in inputs {
        stmt.extend_from_slice(&x.to_le_bytes());
    }

    let (word_p, wire_p, opening) = {
        let mut out = None;
        for _ in 0..16 {
            let mut tp = BinTranscript::new(PROTOCOL);
            let mut sp = ZkSlabProver::commit_uniform(
                layout.clone(),
                &data,
                &shapes,
                &stmt,
                profile,
                &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
                &mut rng,
                &mut tp,
            )
            .map_err(|e| format!("commit: {e:?}"))?;
            let word_p = sp.run_hidden(&co, &mut rng, &mut tp).map_err(|e| format!("prove word: {e:?}"))?;
            let wire_p = sp.run_hidden(&wiring, &mut rng, &mut tp).map_err(|e| format!("prove wiring: {e:?}"))?;
            match sp.open_slab(&mut tp) {
                Ok(opening) => {
                    out = Some((word_p, wire_p, opening));
                    break;
                }
                Err(ZkSlabError::GeneralPosition) => continue,
                Err(e) => return Err(format!("open: {e:?}")),
            }
        }
        out.ok_or_else(|| "open: GeneralPosition".to_string())?
    };

    let mut tv = BinTranscript::new(PROTOCOL);
    let mut sv = ZkSlabVerifier::new_for_opening(
        layout,
        &shapes,
        &opening,
        &stmt,
        profile,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut tv,
    )
    .map_err(|e| format!("verifier init: {e:?}"))?;
    sv.run_hidden(&co, &word_p, &mut tv).map_err(|e| format!("verify word: {e:?}"))?;
    sv.run_hidden(&wiring, &wire_p, &mut tv).map_err(|e| format!("verify wiring: {e:?}"))?;
    sv.finish_slab(&opening, &mut tv).map_err(|e| format!("finish: {e:?}"))?;
    Ok(())
}

/// Exact `honestEnv` from `PanZk/Layerless/WprgEmit.lean`:
/// native asset `1`, fee `2`; legs `(1, 7, in, sameNext=1)`, `(1, 5, out, sameNext=0)`,
/// `(9, 40, in, sameNext=1)`, `(9, 40, out, sameNext=0)`.
const HONEST_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 2,
    1, 7, 0, 1,
    1, 5, 1, 0,
    9, 40, 0, 1,
    9, 40, 1, 0,
];

/// Exact `splitEnv` from `PanZk/Layerless/WprgEmit.lean`:
/// identical turn with the native asset split into two runs (`sameNext = 0` at leg 0, `1 <= 1`).
const SPLIT_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 2,
    1, 7, 0, 0,
    1, 5, 1, 0,
    9, 40, 0, 1,
    9, 40, 1, 0,
];

/// Split-run inflation / overburn forgery: native asset `1` split into two single-leg runs
/// `(1, 2, in, 0)` and `(1, 2, in, 0)` against `fee = 2` (`lax_split_overburns_fee` pattern),
/// plus an unbacked non-native run `(9, 10, out, 0)` / `(9, 10, out, 0)`.
const SPLIT_INFLATION_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 2,
    1, 2, 0, 0,
    1, 2, 0, 0,
    9, 10, 1, 0,
    9, 10, 1, 0,
];

/// Single-word 64-bit wraparound attack (`word64_accumulator_wraps`): two outputs of `2^63` of
/// asset `9` with zero inputs sum to `0 mod 2^64`, but the Lean kernel's 128-bit accumulator
/// rejects it (`hi = 1 != 0`).
const WRAP64_INFLATION_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 5, 0, 1,
    1, 5, 1, 0,
    9, 1u64 << 63, 1, 1,
    9, 1u64 << 63, 1, 0,
];

#[test]
fn lean_conservation_k4_wprog_byte_identity_and_shape() {
    assert_eq!(CONSERVATION_K4_WPROG.len(), 13_858, "exact Lean conservationKernelWprg byte size");
    assert_eq!(
        hex_lower(&sha256(CONSERVATION_K4_WPROG)),
        EXPECTED_SHA256,
        "conservation_k4.wprog SHA-256 must match PanZk.Layerless.WprgEmit.conservationKernelWprg"
    );

    let bundle = WordCircuitBundle::from_lean_wprg_bytes(CONSERVATION_K4_WPROG)
        .expect("WordCircuitBundle decodes Lean WPRG v1 bytes");
    let sys = WordSystem::from_bytes(CONSERVATION_K4_WPROG)
        .expect("WordSystem::from_bytes auto-detects Lean WPRG v1 bytes");

    // Matches the `#guard` on `conservationCircuit` in `PanZk.Layerless.WprgEmit`.
    assert_eq!(bundle.num_words(), 247);
    assert_eq!(bundle.input_words, 25);
    assert_eq!(bundle.output_offset, 222);
    assert_eq!(bundle.output_words, 25);
    assert_eq!(bundle.and_system.num_rows(), 222);
    assert!(bundle.mul_rows.is_empty());
    assert_eq!(bundle.and_system, sys);

    // Exact byte-for-byte re-encoding roundtrip.
    let reencoded = bundle.to_lean_wprg_bytes().expect("re-encode Lean WPRG v1");
    assert_eq!(reencoded.as_slice(), CONSERVATION_K4_WPROG);
}

#[test]
fn lean_conservation_k4_zk_slab_accepts_honest_and_rejects_split_and_wrap_forgeries() {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(CONSERVATION_K4_WPROG).unwrap();

    // 1. Honest 2-asset turn (`honestEnv`): verdict == 1 and verifies on ZkSlab in Uniform mode.
    let honest_wit = solve_causal_wprg_witness(&bundle, &HONEST_ENV);
    assert_eq!(honest_wit[bundle.output_offset + 4], 1, "honest 2-asset conservation yields verdict 1");
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        run_zk_slab_roundtrip(&bundle, &HONEST_ENV, &honest_wit, profile, [0x11; 32])
            .expect("honest 2-asset conservation proof must verify");
    }

    // 2. Honest 128-bit carry-exercising 2-asset turn: inputs `(2^63 + 5) + (2^63 + 5)` = `2^64 + 10`
    //    balancing output `(2^63 + 3) + (2^63 + 5)` plus `fee = 2`.
    let carry_env: [u64; 25] = [
        0, 0, 0, 0, 0, 0, 0, 1, 2,
        1, (1u64 << 63) + 5, 0, 1,
        1, (1u64 << 63) + 5, 0, 1,
        1, (1u64 << 63) + 3, 1, 1,
        1, (1u64 << 63) + 5, 1, 0,
    ];
    let carry_wit = solve_causal_wprg_witness(&bundle, &carry_env);
    assert_eq!(carry_wit[bundle.output_offset + 4], 1, "128-bit carry conservation yields verdict 1");
    run_zk_slab_roundtrip(
        &bundle,
        &carry_env,
        &carry_wit,
        BinZkProfile::Everyday80,
        [0x12; 32],
    )
    .expect("128-bit carry-exercising honest turn must verify");

    // 3. Adversarial rejections: split-run (`splitEnv`), split-run inflation, and 64-bit wraparound.
    for (idx, (label, env)) in [
        ("splitEnv", &SPLIT_ENV),
        ("split_inflation", &SPLIT_INFLATION_ENV),
        ("wrap64_inflation", &WRAP64_INFLATION_ENV),
    ]
    .into_iter()
    .enumerate()
    {
        let wit = solve_causal_wprg_witness(&bundle, env);
        assert_eq!(wit[bundle.output_offset + 4], 0, "{label} must produce verdict 0");

        // (a) Honest witness (verdict == 0) cannot satisfy verifier pinning verdict == 1 (caught by hiding Wiring).
        let err_wire = run_zk_slab_roundtrip(
            &bundle,
            env,
            &wit,
            BinZkProfile::Everyday80,
            [0x40 + idx as u8; 32],
        )
        .unwrap_err();
        assert!(
            err_wire.starts_with("prove wiring:") || err_wire.starts_with("verify wiring:"),
            "{label} honest witness must fail wiring verdict==1 pin, got: {err_wire}"
        );

        // (b) Tampering verdict word to 1 passes Wiring, so hiding WordAndCo MUST reject it!
        let mut forged_wit = wit.clone();
        forged_wit[bundle.output_offset + 4] = 1;
        assert!(!bundle.eval_check(&forged_wit));
        let err_word = run_zk_slab_roundtrip(
            &bundle,
            env,
            &forged_wit,
            BinZkProfile::Everyday80,
            [0x50 + idx as u8; 32],
        )
        .unwrap_err();
        assert!(
            err_word.starts_with("prove word:") || err_word.starts_with("verify word:"),
            "{label} forged verdict==1 witness must fail WordAndCo, got: {err_word}"
        );
    }
}
