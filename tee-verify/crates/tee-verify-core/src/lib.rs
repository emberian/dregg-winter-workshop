// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Canonical standalone multi-vendor hardware TEE attestation verifier.
//!
//! Unifies verification for all three enclave vendors under one fail-closed, offline-capable
//! core with real embedded vendor trust anchors:
//!
//! - **AMD SEV-SNP** ([`snp`], [`snp_chain`]): v2/v3/v4/v5 `1184 B` hardware reports, embedded
//!   Milan/Genoa/Turin AMD KDS `ARK <- ASK <- VCEK` X.509 verification (RSASSA-PSS-SHA384),
//!   VCEK AMD extension corroboration (`REPORTED_TCB`, `CHIP_ID`), launch policy enforcement
//!   (no DEBUG, no MIGRATE_MA, VMPL, GUEST_SVN), and X.509 CRL revocation checks.
//! - **Intel TDX DCAP v4** ([`tdx`]): ECDSA-P256 QE report signature, PCK X.509 chain to the
//!   pinned `Intel SGX Root CA`, full Intel DCAP collateral checks (`QuoteCollateralV3`: FMSPC,
//!   TCB info, QE identity, PCK & Root CRLs via `dcap-qvl`), TD debug refusal, and TD 1.5
//!   `MR_SERVICETD` pinning.
//! - **AWS Nitro Enclaves** ([`nitro`]): CBOR `COSE_Sign1` ES384 (P-384) attestation documents,
//!   X.509 chain to the pinned `AWS Nitro Enclaves Root G1`, PCR0/PCR1/PCR2 extraction,
//!   `user_data`/`nonce`/`public_key` binding, and fail-closed wall-clock freshness.
//!
//! Synthetic X.509 PKI and mock evidence builders live strictly behind the non-default
//! `insecure-synthetic-pki` feature (or `#[cfg(test)]`) and are never compiled into default
//! production builds.

pub mod nitro;
pub mod snp;
pub mod snp_chain;
pub mod tdx;
pub mod types;
pub mod x509_chain;

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
pub mod synthetic;

pub use nitro::{
    aws_nitro_root_der, check_nitro_freshness, fold_pcrs, verify_nitro, verify_nitro_core,
    NitroError, NitroVerifiedReport, NitroVerifier, AWS_NITRO_ROOT_PEM, AWS_NITRO_ROOT_SHA256,
    DEFAULT_MAX_DOC_AGE_SECS, MAX_FUTURE_SKEW_SECS,
};
pub use snp::{
    amd_kds_cert_chain_url, amd_kds_crl_url, policy_bits, verify_snp_cert_chain,
    verify_snp_cert_chain_at, verify_snp_evidence, verify_snp_evidence_with_crl_requirement,
    verify_snp_signature, SnpChainError, SnpError, SnpPolicy, SnpProduct, SnpReport, SnpTrust,
    SnpVerified, SnpVerifier, TcbVersion, VcekEndorsement, PRODUCTION_MIN_SNP_TCB,
    REPORT_LEN as SNP_REPORT_LEN,
};
pub use tdx::{
    check_pck_chain_roots_at_pinned, fold_tdx_measurement, intel_sgx_root_ca_der,
    parse_collateral_json, service_td_ok, verify_tdx_chain_only, QuoteCollateralV3, TdxError,
    TdxVerifiedReport, TdxVerifier, DEFAULT_ACCEPTED_STATUS, INTEL_SGX_ROOT_CA_PEM,
    INTEL_SGX_ROOT_CA_SHA256, MR_LEN,
    NO_SERVICE_TD, TEE_TYPE_TDX,
};
pub use types::{
    Evidence, TcbStatus, TeeVendor, TrustAnchors, VerifiedAttestation, VerifiedDetails,
    VerifyError, VerifyPolicy, VerifyTime,
};
pub use x509_chain::{root_certificate, verify_chain, CrlError};

/// Verify any vendor's native hardware evidence against `anchors` at `time` under the default
/// strict [`VerifyPolicy`].
pub fn verify_evidence(
    evidence: &Evidence,
    anchors: &TrustAnchors,
    time: VerifyTime,
) -> Result<VerifiedAttestation, VerifyError> {
    verify_evidence_with_policy(evidence, anchors, time, &VerifyPolicy::default())
}

/// Verify any vendor's native hardware evidence against `anchors` at `time` under an explicit
/// [`VerifyPolicy`].
pub fn verify_evidence_with_policy(
    evidence: &Evidence,
    anchors: &TrustAnchors,
    time: VerifyTime,
    policy: &VerifyPolicy,
) -> Result<VerifiedAttestation, VerifyError> {
    let vendor = evidence.vendor();
    let roots = anchors.for_vendor(vendor);
    if roots.is_empty() {
        return Err(VerifyError::NoPinnedRoot(vendor));
    }

    match evidence {
        Evidence::Nitro(doc) => {
            let rep = verify_nitro(doc, roots, time).map_err(map_nitro_err)?;
            check_report_data(policy, rep.user_data.as_deref())?;
            let report_data = rep.user_data.clone().unwrap_or_default();
            Ok(VerifiedAttestation {
                vendor: TeeVendor::AwsNitro,
                measurement: rep.pcr0,
                folded_measurement: rep.folded_measurement,
                report_data,
                tcb: rep.tcb,
                details: VerifiedDetails::Nitro(Box::new(rep)),
            })
        }
        Evidence::SevSnp {
            report,
            vcek,
            ask,
            ark,
        } => {
            let verified = verify_snp_evidence_with_crl_requirement(
                report,
                vcek,
                ask,
                ark,
                roots,
                &anchors.amd_crls,
                &policy.snp,
                policy.snp_product,
                time.now_unix,
                policy.require_crl,
            )
            .map_err(map_snp_err)?;
            if policy.require_tcb_met && verified.tcb.is_refusal() {
                return Err(VerifyError::TcbBelowPolicy(format!(
                    "SNP VCEK TCB {:?} below policy minimum {:?}",
                    verified.vcek.tcb, policy.snp.min_tcb
                )));
            }
            check_report_data(policy, Some(&verified.report.report_data))?;
            let measurement = verified.report.measurement;
            let folded_measurement = verified.report.folded_measurement();
            let report_data = verified.report.report_data.to_vec();
            let tcb = verified.tcb;
            Ok(VerifiedAttestation {
                vendor: TeeVendor::AmdSevSnp,
                measurement,
                folded_measurement,
                report_data,
                tcb,
                details: VerifiedDetails::SevSnp(Box::new(verified)),
            })
        }
        Evidence::Tdx(quote) => {
            let rep = if let Some(collateral) = &anchors.tdx_collateral {
                // Full DCAP collateral verification always anchors to Intel SGX Root CA;
                // refuse unless the caller's Intel anchors actually pin that root.
                let intel_root_der = intel_sgx_root_ca_der();
                if !roots.iter().any(|r| r.as_slice() == intel_root_der.as_slice()) {
                    return Err(VerifyError::UnpinnedRoot);
                }
                let now_secs = u64::try_from(time.now_unix).map_err(|_| {
                    VerifyError::Freshness("verification time is before the Unix epoch".into())
                })?;
                let mut v = TdxVerifier::new(collateral.clone())
                    .with_accepted_statuses(policy.tdx_accepted_statuses.iter().cloned())
                    .with_accepted_service_tds(policy.tdx_accepted_service_tds.iter().copied());
                if policy.tdx_allow_debug {
                    v = v.allow_debug_tds_insecure();
                }
                let rep = v.verify_tdx_core(quote, now_secs).map_err(map_tdx_err)?;
                let mut crls = anchors.intel_crls.clone();
                if policy.require_crl {
                    for crl in [&collateral.root_ca_crl, &collateral.pck_crl] {
                        if !crls.contains(crl) {
                            crls.push(crl.clone());
                        }
                    }
                }
                tdx::verify_intel_crls_for_quote(
                    quote,
                    &crls,
                    time.now_unix,
                    policy.require_crl,
                )
                .map_err(map_tdx_err)?;
                rep
            } else if policy.require_tdx_collateral {
                return Err(VerifyError::MissingCollateral);
            } else {
                let rep = verify_tdx_chain_only(
                    quote,
                    roots,
                    &anchors.intel_crls,
                    policy.tdx_allow_debug,
                    time.now_unix,
                )
                .map_err(map_tdx_err)?;
                tdx::verify_intel_crls_for_quote(
                    quote,
                    &anchors.intel_crls,
                    time.now_unix,
                    policy.require_crl,
                )
                .map_err(map_tdx_err)?;
                rep
            };

            if policy.require_tcb_met && rep.tcb.is_refusal() {
                return Err(VerifyError::TcbBelowPolicy(format!(
                    "TDX DCAP status {:?} (advisories: {:?}) not in accepted set {:?}",
                    rep.status, rep.advisory_ids, policy.tdx_accepted_statuses
                )));
            }
            check_report_data(policy, Some(&rep.report_data))?;
            let measurement = rep.mr_td;
            let folded_measurement = rep.measurement;
            let report_data = rep.report_data.to_vec();
            let tcb = rep.tcb;
            Ok(VerifiedAttestation {
                vendor: TeeVendor::IntelTdx,
                measurement,
                folded_measurement,
                report_data,
                tcb,
                details: VerifiedDetails::Tdx(Box::new(rep)),
            })
        }
    }
}

/// Enforce [`VerifyPolicy::expected_report_data`] against what the verified evidence carries.
fn check_report_data(policy: &VerifyPolicy, carried: Option<&[u8]>) -> Result<(), VerifyError> {
    let Some(expected) = &policy.expected_report_data else {
        return Ok(());
    };
    match carried {
        None => Err(VerifyError::ReportData(
            "the evidence carries no report data, and the policy expects some".into(),
        )),
        Some(got) if got == expected.as_slice() => Ok(()),
        Some(_) => Err(VerifyError::ReportData(
            "the evidence does not bind the expected report data".into(),
        )),
    }
}

fn map_nitro_err(e: NitroError) -> VerifyError {
    match e {
        NitroError::CertChain(ref s) if s == "chain does not end at a pinned root" => {
            VerifyError::UnpinnedRoot
        }
        NitroError::CertChain(s) => VerifyError::Chain(s),
        NitroError::Signature(s) => VerifyError::Signature(s),
        NitroError::Freshness(s) => VerifyError::Freshness(s),
        other => VerifyError::Parse(other.to_string()),
    }
}

fn map_snp_err(e: SnpError) -> VerifyError {
    match e {
        SnpError::NoPinnedRoots => VerifyError::NoPinnedRoot(TeeVendor::AmdSevSnp),
        SnpError::Chain(SnpChainError::UnpinnedRoot) => VerifyError::UnpinnedRoot,
        SnpError::Chain(SnpChainError::Revoked { cert }) => {
            VerifyError::Revoked(format!("{cert} revoked by AMD CRL"))
        }
        SnpError::Chain(SnpChainError::MissingCrl { cert }) => VerifyError::MissingCrl {
            vendor: TeeVendor::AmdSevSnp,
            cert,
        },
        SnpError::Chain(SnpChainError::CrlNotCurrent(s))
        | SnpError::Chain(SnpChainError::CrlSignature(s)) => VerifyError::Revoked(s),
        SnpError::Chain(SnpChainError::CrlIssuerUnknown) => {
            VerifyError::Revoked(SnpChainError::CrlIssuerUnknown.to_string())
        }
        SnpError::Chain(c) => VerifyError::Chain(c.to_string()),
        SnpError::Signature(s) => VerifyError::Signature(s),
        SnpError::TooShort(_) | SnpError::Parse(_) => VerifyError::Parse(e.to_string()),
        other => VerifyError::Policy(other.to_string()),
    }
}

fn map_tdx_err(e: TdxError) -> VerifyError {
    match e {
        TdxError::UnpinnedRoot => VerifyError::UnpinnedRoot,
        TdxError::CertChain(s) => VerifyError::Chain(s),
        TdxError::Crl(s) => VerifyError::Revoked(s),
        TdxError::MissingCrl(cert) => VerifyError::MissingCrl {
            vendor: TeeVendor::IntelTdx,
            cert,
        },
        TdxError::Signature(s) => VerifyError::Signature(s),
        TdxError::DebugTd
        | TdxError::UnpinnedServiceTd(_)
        | TdxError::TdAttributes(_)
        | TdxError::UntrustedSeam(_) => VerifyError::Policy(e.to_string()),
        TdxError::DcapVerify(s) => VerifyError::Chain(s),
        TdxError::UntrustedQe(_) => VerifyError::Chain(e.to_string()),
        TdxError::Parse(s) => VerifyError::Parse(s),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synthetic;

    const NOW: i64 = 1_800_000_000;

    #[test]
    fn unified_verify_evidence_all_three_vendors_and_rejection_paths() {
        let nitro_pki = synthetic::vendor_pki(TeeVendor::AwsNitro, "nitro");
        let snp_pki = synthetic::vendor_pki(TeeVendor::AmdSevSnp, "snp");
        let tdx_pki = synthetic::vendor_pki(TeeVendor::IntelTdx, "tdx");

        let anchors = TrustAnchors {
            aws_nitro: vec![nitro_pki.root.clone()],
            amd_ark: vec![snp_pki.root.clone()],
            intel_root: vec![tdx_pki.root.clone()],
            ..Default::default()
        };
        let time = VerifyTime::at(NOW);
        let measurement = [0x42u8; 48];
        let report_data = [0x99u8; 64];

        // 1. AWS Nitro (including nonce + public_key + PCR0/1/2)
        let nitro_doc = synthetic::nitro_doc_full(
            &nitro_pki,
            measurement,
            [0x11u8; 48],
            [0x22u8; 48],
            Some(&report_data),
            Some(b"fresh-nitro-nonce"),
            Some(b"nitro-enclave-pubkey"),
            NOW as u64 * 1000,
            &[&nitro_pki.root, &nitro_pki.int],
        );
        let att_n = verify_evidence(&Evidence::Nitro(nitro_doc.clone()), &anchors, time).unwrap();
        assert_eq!(att_n.vendor, TeeVendor::AwsNitro);
        assert_eq!(att_n.measurement, measurement);
        assert_eq!(att_n.report_data, report_data);
        assert_eq!(att_n.tcb, TcbStatus::NoPolicyOnPlatform);
        if let VerifiedDetails::Nitro(det) = att_n.details {
            assert_eq!(det.nonce.as_deref(), Some(&b"fresh-nitro-nonce"[..]));
            assert_eq!(det.public_key.as_deref(), Some(&b"nitro-enclave-pubkey"[..]));
            assert_eq!(det.pcr1, [0x11u8; 48]);
            assert_eq!(det.pcr2, [0x22u8; 48]);
        } else {
            panic!("expected Nitro details");
        }

        // CBOR Tag 18 wrapped COSE_Sign1 is also accepted.
        let mut tagged = vec![0xD2u8]; // major 6, tag 18
        tagged.extend_from_slice(&nitro_doc);
        verify_evidence(&Evidence::Nitro(tagged), &anchors, time)
            .expect("CBOR Tag 18 COSE_Sign1 must verify");

        // 2. AMD SEV-SNP (full VCEK corroboration + launch policy + TCB floor). These synthetic
        // chains deliberately have no CRLs, so they use the explicit offline policy.
        let offline = VerifyPolicy::chain_only_offline();
        let snp_ev = synthetic::evidence(TeeVendor::AmdSevSnp, &snp_pki, measurement, report_data, NOW)
            .unwrap();
        let att_s = verify_evidence_with_policy(&snp_ev, &anchors, time, &offline).unwrap();
        assert_eq!(att_s.vendor, TeeVendor::AmdSevSnp);
        assert_eq!(att_s.measurement, measurement);
        assert_eq!(att_s.report_data, report_data);
        assert_eq!(att_s.tcb, TcbStatus::MetPolicy);

        // Stricter TCB floor causes fail-closed TcbBelowPolicy.
        let high_tcb = TcbVersion {
            microcode: 250,
            ..synthetic::DEFAULT_SYNTH_SNP_TCB
        };
        let strict_pol = offline.clone().with_snp_policy(SnpPolicy::new(high_tcb, 0));
        assert!(matches!(
            verify_evidence_with_policy(&snp_ev, &anchors, time, &strict_pol),
            Err(VerifyError::TcbBelowPolicy(_))
        ));

        // 3. Intel TDX (fresh random ephemeral AK per quote, chain-only reports CollateralNotProvided)
        let q1 = synthetic::tdx_quote(&tdx_pki, measurement, report_data);
        let q2 = synthetic::tdx_quote(&tdx_pki, measurement, report_data);
        assert_ne!(
            &q1[tdx::TDX_SIGNED_LEN + 4 + 64..tdx::TDX_SIGNED_LEN + 4 + 128],
            &q2[tdx::TDX_SIGNED_LEN + 4 + 64..tdx::TDX_SIGNED_LEN + 4 + 128],
            "synthetic TDX quotes must use fresh ephemeral attestation keys, not a hardcoded key"
        );
        // The default policy does not accept a quote whose TCB nobody evaluated.
        assert_eq!(
            verify_evidence(&Evidence::Tdx(q1.clone()), &anchors, time).unwrap_err(),
            VerifyError::MissingCollateral
        );
        // Dropping only the collateral requirement does not silently drop mandatory PCK
        // revocation coverage; `chain_only_offline` is the explicit opt-out for both.
        let chain_with_crl = VerifyPolicy::default().with_require_tdx_collateral(false);
        assert_eq!(
            verify_evidence_with_policy(
                &Evidence::Tdx(q1.clone()),
                &anchors,
                time,
                &chain_with_crl,
            )
            .unwrap_err(),
            VerifyError::MissingCrl {
                vendor: TeeVendor::IntelTdx,
                cert: "PCK leaf",
            }
        );
        let att_t =
            verify_evidence_with_policy(&Evidence::Tdx(q1.clone()), &anchors, time, &offline)
                .unwrap();
        assert_eq!(att_t.vendor, TeeVendor::IntelTdx);
        assert_eq!(att_t.measurement, measurement);
        assert_eq!(att_t.report_data, report_data);
        assert_eq!(att_t.tcb, TcbStatus::CollateralNotProvided);

        // Strict collateral policy rejects TDX quotes without collateral.
        assert_eq!(
            verify_evidence_with_policy(
                &Evidence::Tdx(q1.clone()),
                &anchors,
                time,
                &VerifyPolicy::strict_with_collateral(),
            )
            .unwrap_err(),
            VerifyError::MissingCollateral
        );

        // Unpinned root rejected with exact error string for all three vendors.
        let foreign_anchors = TrustAnchors {
            aws_nitro: vec![synthetic::vendor_pki(TeeVendor::AwsNitro, "other").root],
            amd_ark: vec![synthetic::vendor_pki(TeeVendor::AmdSevSnp, "other").root],
            intel_root: vec![synthetic::vendor_pki(TeeVendor::IntelTdx, "other").root],
            ..Default::default()
        };
        for ev in [Evidence::Nitro(nitro_doc.clone()), snp_ev.clone(), Evidence::Tdx(q1.clone())] {
            let err =
                verify_evidence_with_policy(&ev, &foreign_anchors, time, &offline).unwrap_err();
            assert_eq!(err, VerifyError::UnpinnedRoot);
            assert_eq!(err.to_string(), "chain does not end at a pinned root");
        }

        // Report-data binding: the expected 64 bytes pass for every vendor, any other value is
        // refused, and a Nitro document with no `user_data` is refused instead of reading as
        // empty report data.
        let bound = offline.clone().with_expected_report_data(report_data);
        let mut other = report_data;
        other[63] ^= 1;
        let unbound = offline.clone().with_expected_report_data(other);
        for ev in [Evidence::Nitro(nitro_doc), snp_ev, Evidence::Tdx(q1)] {
            let att = verify_evidence_with_policy(&ev, &anchors, time, &bound).unwrap();
            assert_eq!(att.report_data, report_data);
            assert!(matches!(
                verify_evidence_with_policy(&ev, &anchors, time, &unbound),
                Err(VerifyError::ReportData(_))
            ));
        }
        let no_user_data = synthetic::nitro_doc_full(
            &nitro_pki,
            measurement,
            [0x11u8; 48],
            [0x22u8; 48],
            None,
            Some(b"fresh-nitro-nonce"),
            None,
            NOW as u64 * 1000,
            &[&nitro_pki.root, &nitro_pki.int],
        );
        let ev = Evidence::Nitro(no_user_data);
        assert!(verify_evidence(&ev, &anchors, time).unwrap().report_data.is_empty());
        assert!(matches!(
            verify_evidence_with_policy(&ev, &anchors, time, &bound),
            Err(VerifyError::ReportData(_))
        ));
    }

    #[test]
    fn production_snp_floor_and_complete_crl_policy_have_refuting_tests() {
        let make = |microcode| {
            let tcb = TcbVersion {
                microcode,
                ..PRODUCTION_MIN_SNP_TCB
            };
            let bundle = synthetic::build_snp_pki_bundle(
                SnpProduct::Milan,
                tcb,
                synthetic::default_synth_chip_id(),
                None,
                false,
            );
            let fields = synthetic::SnpFields {
                version: 4,
                guest_svn: 0,
                policy: policy_bits::RESERVED_MBO,
                vmpl: 0,
                sig_algo: snp::SIG_ALGO_ECDSA_P384_SHA384,
                key_info: 0,
                reported_tcb: tcb,
                current_tcb: None,
                chip_id: bundle.hw_id,
                measurement: [0x42; 48],
                report_data: [0x99; 64],
            };
            let evidence = Evidence::SevSnp {
                report: synthetic::snp_report_from_fields(&bundle.pki, &fields, SnpProduct::Milan),
                vcek: bundle.pki.leaf.clone(),
                ask: bundle.pki.int.clone(),
                ark: bundle.pki.root.clone(),
            };
            let anchors = TrustAnchors {
                amd_ark: vec![bundle.pki.root.clone()],
                amd_crls: vec![bundle.ark_crl(&[], 2100), bundle.ask_crl(&[], 2100)],
                ..Default::default()
            };
            (evidence, anchors, bundle)
        };

        assert_ne!(VerifyPolicy::default().snp.min_tcb, TcbVersion::ZERO);
        let (good, good_anchors, good_bundle) = make(PRODUCTION_MIN_SNP_TCB.microcode);
        assert_eq!(
            verify_evidence(&good, &good_anchors, VerifyTime::at(NOW))
                .unwrap()
                .tcb,
            TcbStatus::MetPolicy
        );

        // A correctly signed VCEK/report pair one microcode rung below production is rejected by
        // the default policy itself, not by a test-only raised floor.
        let low_tcb = TcbVersion {
            microcode: PRODUCTION_MIN_SNP_TCB.microcode - 1,
            ..PRODUCTION_MIN_SNP_TCB
        };
        let (low, low_anchors, _) = make(low_tcb.microcode);
        assert!(matches!(
            verify_evidence(&low, &low_anchors, VerifyTime::at(NOW)),
            Err(VerifyError::TcbBelowPolicy(_))
        ));
        verify_evidence_with_policy(
            &low,
            &low_anchors,
            VerifyTime::at(NOW),
            &VerifyPolicy::default().with_min_snp_tcb(TcbVersion::ZERO),
        )
        .expect("the zero floor is an explicit opt-out");
        let mut no_crls = low_anchors.clone();
        no_crls.amd_crls.clear();
        verify_evidence_with_policy(
            &low,
            &no_crls,
            VerifyTime::at(NOW),
            &VerifyPolicy::chain_only_offline(),
        )
        .expect("offline mode explicitly permits synthetic chains without CRLs");

        let mut missing = good_anchors.clone();
        missing.amd_crls.clear();
        assert_eq!(
            verify_evidence(&good, &missing, VerifyTime::at(NOW)).unwrap_err(),
            VerifyError::MissingCrl {
                vendor: TeeVendor::AmdSevSnp,
                cert: "VCEK",
            }
        );
        missing.amd_crls = vec![good_bundle.ark_crl(&[], 2100)];
        assert!(matches!(
            verify_evidence(&good, &missing, VerifyTime::at(NOW)),
            Err(VerifyError::MissingCrl {
                vendor: TeeVendor::AmdSevSnp,
                cert: "VCEK",
            })
        ));
        missing.amd_crls = vec![good_bundle.ask_crl(&[], 2100)];
        assert!(matches!(
            verify_evidence(&good, &missing, VerifyTime::at(NOW)),
            Err(VerifyError::MissingCrl {
                vendor: TeeVendor::AmdSevSnp,
                cert: "ASK",
            })
        ));

        let mut revoked = good_anchors.clone();
        revoked.amd_crls[1] = good_bundle.ask_crl(&[synthetic::SYNTH_VCEK_SERIAL], 2100);
        assert!(matches!(
            verify_evidence(&good, &revoked, VerifyTime::at(NOW)),
            Err(VerifyError::Revoked(_))
        ));
        let mut expired = good_anchors.clone();
        expired.amd_crls[0] = good_bundle.ark_crl(&[], 2021);
        assert!(matches!(
            verify_evidence(&good, &expired, VerifyTime::at(NOW)),
            Err(VerifyError::Revoked(_))
        ));
        let mut forged = good_anchors;
        forged.amd_crls[0] = good_bundle.forged_ark_crl(&[], 2100);
        assert!(matches!(
            verify_evidence(&good, &forged, VerifyTime::at(NOW)),
            Err(VerifyError::Revoked(_))
        ));
    }

    #[test]
    fn x509_pathlen_ca_leaf_cose_headers_snp_product_and_tdx_invariants_fail_closed() {
        use ciborium::value::Value as CborValue;
        use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose};

        // 1. CA pathLenConstraint=0 must reject a sub-CA below it.
        let rk = KeyPair::generate_for(&rcgen::PKCS_ECDSA_P384_SHA384).unwrap();
        let mut rp = CertificateParams::new(Vec::<String>::new()).unwrap();
        rp.distinguished_name.push(DnType::CommonName, "root");
        rp.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        rp.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        let root_cert = rp.self_signed(&rk).unwrap();

        let ik = KeyPair::generate_for(&rcgen::PKCS_ECDSA_P384_SHA384).unwrap();
        let mut ip = CertificateParams::new(Vec::<String>::new()).unwrap();
        ip.distinguished_name.push(DnType::CommonName, "int-pl0");
        ip.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
        ip.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        let int_cert = ip.signed_by(&ik, &Issuer::from_params(&rp, &rk)).unwrap();

        let sk = KeyPair::generate_for(&rcgen::PKCS_ECDSA_P384_SHA384).unwrap();
        let mut sp = CertificateParams::new(Vec::<String>::new()).unwrap();
        sp.distinguished_name.push(DnType::CommonName, "sub-ca");
        sp.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
        sp.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        let sub_cert = sp.signed_by(&sk, &Issuer::from_params(&ip, &ik)).unwrap();

        let lk = KeyPair::generate_for(&rcgen::PKCS_ECDSA_P384_SHA384).unwrap();
        let mut lp = CertificateParams::new(Vec::<String>::new()).unwrap();
        lp.distinguished_name.push(DnType::CommonName, "leaf");
        let leaf_cert = lp.signed_by(&lk, &Issuer::from_params(&sp, &sk)).unwrap();

        let err = verify_chain(
            &[
                leaf_cert.der().as_ref(),
                sub_cert.der().as_ref(),
                int_cert.der().as_ref(),
                root_cert.der().as_ref(),
            ],
            &[root_cert.der().to_vec()],
            NOW,
        )
        .unwrap_err();
        assert!(err.contains("pathLenConstraint"), "{err}");

        // 2. CA certificate impersonating an AWS Nitro end-entity leaf is rejected.
        let ca_as_leaf_pki = synthetic::Pki {
            root: root_cert.der().to_vec(),
            int: int_cert.der().to_vec(),
            leaf: int_cert.der().to_vec(),
            leaf_key: ik.serialized_der().to_vec(),
        };
        let ca_doc = synthetic::nitro_doc(
            &ca_as_leaf_pki,
            [0x11; 48],
            b"ca-leaf",
            NOW as u64 * 1000,
            &[root_cert.der().as_ref()],
        );
        let err = verify_nitro(&ca_doc, &[root_cert.der().to_vec()], VerifyTime::at(NOW))
            .unwrap_err();
        assert!(matches!(err, NitroError::CertChain(ref s) if s.contains("must not be a CA")), "{err}");

        // 3. COSE protected header with duplicate `alg` key or `crit` header (label 2) fails closed.
        let good_pki = synthetic::vendor_pki(TeeVendor::AwsNitro, "cose-dup");
        let good_doc = synthetic::nitro_doc(
            &good_pki,
            [0x22; 48],
            b"ok",
            NOW as u64 * 1000,
            &[&good_pki.root, &good_pki.int],
        );
        for bad_hdr in [
            CborValue::Map(vec![
                (CborValue::Integer(1.into()), CborValue::Integer((-35).into())),
                (CborValue::Integer(1.into()), CborValue::Integer((-7).into())),
            ]),
            CborValue::Map(vec![
                (CborValue::Integer(1.into()), CborValue::Integer((-35).into())),
                (CborValue::Integer(2.into()), CborValue::Array(vec![CborValue::Integer(99.into())])),
            ]),
        ] {
            let mut v: CborValue = ciborium::from_reader(good_doc.as_slice()).unwrap();
            let mut hdr_bytes = Vec::new();
            ciborium::into_writer(&bad_hdr, &mut hdr_bytes).unwrap();
            if let CborValue::Array(parts) = &mut v {
                parts[0] = CborValue::Bytes(hdr_bytes);
            }
            let mut out = Vec::new();
            ciborium::into_writer(&v, &mut out).unwrap();
            assert!(matches!(
                verify_nitro(&out, &[good_pki.root.clone()], VerifyTime::at(NOW)),
                Err(NitroError::CoseParse(_))
            ));
        }

        // 4. SNP explicit product override (Genoa) MUST reject a Milan production ARK!
        let milan = SnpTrust::for_product(SnpProduct::Milan).unwrap();
        let prod_anchors = TrustAnchors::production();
        let err = verify_snp_evidence(
            &[0u8; SNP_REPORT_LEN],
            &milan.ask_der,
            &milan.ask_der,
            &milan.ark_der,
            &prod_anchors.amd_ark,
            &[],
            &SnpPolicy::new(TcbVersion::default(), 0),
            Some(SnpProduct::Genoa),
            NOW,
        )
        .unwrap_err();
        assert_eq!(
            err,
            SnpError::ProductMismatch {
                expected: SnpProduct::Genoa,
                actual: SnpProduct::Milan,
            }
        );

        // 5. TDX chain-only rejects trailing bytes inside sig_slice and non-zero QE REPORTDATA tail.
        let tdx_pki = synthetic::vendor_pki(TeeVendor::IntelTdx, "tdx-inv");
        let q = synthetic::tdx_quote(&tdx_pki, [0x33; 48], [0x44; 64]);
        verify_tdx_chain_only(&q, &[tdx_pki.root.clone()], &[], false, NOW).unwrap();
        let mut q_trail = q.clone();
        let old_sig_len = u32::from_le_bytes(q_trail[632..636].try_into().unwrap());
        q_trail[632..636].copy_from_slice(&(old_sig_len + 4).to_le_bytes());
        q_trail.extend_from_slice(&[0xAA; 4]);
        assert!(matches!(
            verify_tdx_chain_only(&q_trail, &[tdx_pki.root.clone()], &[], false, NOW),
            Err(TdxError::Parse(s)) if s.contains("trailing")
        ));
    }
}
