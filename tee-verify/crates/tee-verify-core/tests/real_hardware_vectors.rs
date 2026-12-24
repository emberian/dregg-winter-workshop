// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real hardware attestation verification tests against production embedded vendor roots.
//!
//! Exercises the default production build of `tee-verify-core` (no synthetic PKI feature):
//! - Captured real AWS Nitro Enclaves attestation document (`nitro_att.bin`)
//! - Captured real Intel TDX DCAP v4 quote (`chutes_tdx_quote.bin`)
//! - Real Intel TDX DCAP v4 UpToDate and OutOfDate quotes + Intel PCS collateral (MIT-licensed
//!   vectors from Phala-Network/dcap-qvl)
//! - Real AMD KDS Milan, Genoa, and Turin ARK/ASK cert chains (their CRLs are tested in
//!   `snp_chain`)

use tee_verify_core::{
    check_pck_chain_roots_at_pinned, verify_evidence, verify_evidence_with_policy,
    verify_nitro_core, verify_tdx_chain_only, Evidence, QuoteCollateralV3, SnpProduct, SnpTrust,
    TcbStatus, TdxVerifier, TeeVendor, TrustAnchors, VerifiedDetails, VerifyError, VerifyPolicy,
    VerifyTime,
};

const REAL_NITRO: &[u8] = include_bytes!("data/nitro_att.bin");
const REAL_CHUTES_TDX: &[u8] = include_bytes!("data/chutes_tdx_quote.bin");
const REAL_TDX_UPTODATE: &[u8] = include_bytes!("data/tdx_quote");
const REAL_TDX_UPTODATE_COLLATERAL: &str = include_str!("data/tdx_quote_collateral.json");
const REAL_TDX_OUTDATED: &[u8] = include_bytes!("data/tdx_quote_outdated");
const REAL_TDX_OUTDATED_COLLATERAL: &str = include_str!("data/tdx_quote_outdated_collateral.json");

#[test]
fn real_aws_nitro_document_verifies_and_rejects_tamper_and_stale() {
    let rep = verify_nitro_core(REAL_NITRO)
        .expect("real AWS Nitro document must verify against embedded AWS Nitro Root G1");
    assert_eq!(rep.user_data.as_deref(), Some(&[0xABu8; 32][..]));
    assert_eq!(rep.tcb, TcbStatus::NoPolicyOnPlatform);
    assert!(rep.timestamp_ms > 1_700_000_000_000);

    // Unified entry point with production anchors and matching freshness timestamp.
    let anchors = TrustAnchors::production();
    let doc_secs = (rep.timestamp_ms / 1000) as i64;
    let att = verify_evidence(
        &Evidence::Nitro(REAL_NITRO.to_vec()),
        &anchors,
        VerifyTime::at(doc_secs + 10),
    )
    .expect("unified verify_evidence accepts real AWS Nitro doc");
    assert_eq!(att.vendor, TeeVendor::AwsNitro);
    assert_eq!(att.measurement, rep.pcr0);
    assert_eq!(att.report_data, vec![0xABu8; 32]);
    assert_eq!(att.tcb, TcbStatus::NoPolicyOnPlatform);

    // Stale doc rejected when freshness window exceeded.
    assert!(matches!(
        verify_evidence(
            &Evidence::Nitro(REAL_NITRO.to_vec()),
            &anchors,
            VerifyTime::at(doc_secs + 7200),
        ),
        Err(VerifyError::Freshness(_))
    ));

    // Tampered payload rejected.
    let mut bad = REAL_NITRO.to_vec();
    let mid = bad.len() / 2;
    bad[mid] ^= 0xFF;
    assert!(verify_nitro_core(&bad).is_err());

    // Truncated doc rejected.
    assert!(verify_nitro_core(&REAL_NITRO[..REAL_NITRO.len() / 2]).is_err());
}

#[test]
fn real_chutes_tdx_v4_quote_verifies_chain_and_signatures_and_extracts_fmspc() {
    let anchors = TrustAnchors::production();
    let at = VerifyTime::at(1_780_000_000);

    // The default policy is the strict one: no collateral, no acceptance.
    assert_eq!(
        verify_evidence(&Evidence::Tdx(REAL_CHUTES_TDX.to_vec()), &anchors, at).unwrap_err(),
        VerifyError::MissingCollateral
    );
    let att = verify_evidence_with_policy(
        &Evidence::Tdx(REAL_CHUTES_TDX.to_vec()),
        &anchors,
        at,
        &VerifyPolicy::chain_only_offline(),
    )
    .expect("real TDX v4 quote verifies PCK chain + QE report + AK binding + quote sig");
    assert_eq!(att.vendor, TeeVendor::IntelTdx);
    assert_ne!(att.measurement, [0u8; 48]);
    assert_eq!(att.report_data.len(), 64);
    assert_eq!(att.tcb, TcbStatus::CollateralNotProvided);
    if let VerifiedDetails::Tdx(tdx_rep) = att.details {
        assert!(tdx_rep.fmspc.is_some(), "real PCK leaf carries Intel FMSPC");
    } else {
        panic!("expected TDX details");
    }

    // Strict collateral policy fails closed when collateral is absent.
    assert_eq!(
        verify_evidence_with_policy(
            &Evidence::Tdx(REAL_CHUTES_TDX.to_vec()),
            &anchors,
            at,
            &VerifyPolicy::strict_with_collateral(),
        )
        .unwrap_err(),
        VerifyError::MissingCollateral
    );

    // Tampered MRTD rejected at quote signature.
    let mut bad = REAL_CHUTES_TDX.to_vec();
    bad[48 + 136] ^= 1;
    let err = verify_tdx_chain_only(&bad, &anchors.intel_root, &[], false, at.now_unix)
        .unwrap_err();
    assert!(err.to_string().contains("quote signature"), "{err}");

    // The second real production quote passes the chain-only TD attribute and TDX module
    // checks too (SEPT_VE_DISABLE set, Intel-signed module).
    verify_tdx_chain_only(REAL_TDX_UPTODATE, &anchors.intel_root, &[], false, 1_751_328_000)
        .expect("real UpToDate TDX quote passes chain-only verification");
}

#[test]
fn real_tdx_v4_full_dcap_collateral_uptodate_and_outdated_enforcement() {
    // 1. UpToDate TDX v4 quote + full Intel PCS collateral.
    let col_ok: QuoteCollateralV3 =
        serde_json::from_str(REAL_TDX_UPTODATE_COLLATERAL).expect("parse UpToDate collateral");
    let now_ok: i64 = 1_751_328_000; // 2025-07-01T00:00:00Z (inside collateral + CRL validity)

    let v = TdxVerifier::new(col_ok.clone());
    let rep = v
        .verify_tdx_core(REAL_TDX_UPTODATE, now_ok as u64)
        .expect("real UpToDate TDX quote passes full DCAP collateral verification");
    assert_eq!(rep.status, "UpToDate");
    assert!(rep.advisory_ids.is_empty());
    assert_eq!(rep.tcb, TcbStatus::MetPolicy);
    assert!(rep.fmspc.is_some(), "FMSPC extracted from real PCK leaf");

    // Also passes unified `verify_evidence_with_policy` under strict collateral policy.
    let anchors_ok = TrustAnchors::production()
        .with_tdx_collateral_json(REAL_TDX_UPTODATE_COLLATERAL)
        .expect("load signed UpToDate collateral JSON");
    let att_ok = verify_evidence_with_policy(
        &Evidence::Tdx(REAL_TDX_UPTODATE.to_vec()),
        &anchors_ok,
        VerifyTime::at(now_ok),
        &VerifyPolicy::strict_with_collateral(),
    )
    .expect("strict unified TDX collateral verification accepts UpToDate quote");
    assert_eq!(att_ok.tcb, TcbStatus::MetPolicy);
    assert_eq!(att_ok.measurement, rep.measurement);
    assert!([rep.rt_mr1, rep.rt_mr2].iter().all(|r| *r != [0; 48]), "a real domain has booted a kernel");

    // Disjoint TCB status policy rejects with TcbBelowPolicy (fail-closed).
    let strict_custom = VerifyPolicy::strict_with_collateral()
        .with_tdx_accepted_statuses(["CustomRequiredStatus"]);
    let err = verify_evidence_with_policy(
        &Evidence::Tdx(REAL_TDX_UPTODATE.to_vec()),
        &anchors_ok,
        VerifyTime::at(now_ok),
        &strict_custom,
    )
    .unwrap_err();
    assert!(matches!(err, VerifyError::TcbBelowPolicy(_)), "got {err:?}");

    // Tampering TCB info signature in collateral must fail closed.
    let mut bad_col = col_ok;
    bad_col.tcb_info_signature[0] ^= 0xFF;
    assert!(TdxVerifier::new(bad_col)
        .verify_tdx_core(REAL_TDX_UPTODATE, now_ok as u64)
        .is_err());

    // 2. Out-of-TCB / unsupported-TCB-level TDX v4 quote + full Intel PCS collateral:
    //    must fail closed during DCAP collateral TCB evaluation.
    let col_old: QuoteCollateralV3 =
        serde_json::from_str(REAL_TDX_OUTDATED_COLLATERAL).expect("parse OutOfDate collateral");
    let now_old: i64 = 1_772_323_200; // 2026-03-01T00:00:00Z (inside collateral + CRL validity)

    let err_core = TdxVerifier::new(col_old.clone())
        .verify_tdx_core(REAL_TDX_OUTDATED, now_old as u64)
        .unwrap_err();
    assert!(
        err_core.to_string().contains("TCB") || err_core.to_string().contains("DCAP"),
        "expected TCB/DCAP rejection, got {err_core}"
    );

    let anchors_old = TrustAnchors::production()
        .with_tdx_collateral_json(REAL_TDX_OUTDATED_COLLATERAL)
        .expect("load signed OutOfDate collateral JSON");
    assert!(verify_evidence_with_policy(
        &Evidence::Tdx(REAL_TDX_OUTDATED.to_vec()),
        &anchors_old,
        VerifyTime::at(now_old),
        &VerifyPolicy::strict_with_collateral(),
    )
    .is_err());
}

#[test]
fn real_amd_production_roots_verify_and_intel_root_pin_rejects_wrong_root() {
    for product in [SnpProduct::Milan, SnpProduct::Genoa, SnpProduct::Turin] {
        let trust = SnpTrust::for_product(product).expect("AMD roots load");
        tee_verify_core::verify_chain(
            &[trust.ask_der.as_slice(), trust.ark_der.as_slice()],
            std::slice::from_ref(&trust.ark_der),
            1_800_000_000,
        )
        .expect("real AMD ASK <- ARK RSA-PSS-SHA384 chain verifies");
    }

    // Wrong root rejected by check_pck_chain_roots_at_pinned.
    assert!(check_pck_chain_roots_at_pinned(
        tee_verify_core::AWS_NITRO_ROOT_PEM.as_bytes()
    )
    .is_err());
}
