// SPDX-License-Identifier: AGPL-3.0-or-later
//! Intel TDX DCAP attestation quote verifier, in two modes:
//!
//! 1. **Full DCAP collateral verification ([`TdxVerifier`], backed by `dcap-qvl`):**
//!    - Verifies quote version 4 or 5, attestation key type ECDSA-P256, `TEE_TYPE_TDX` (`0x81`), and
//!      refuses debug TDs (`TD_ATTRIBUTES.DEBUG == 1`) unless explicitly permitted.
//!    - Defense-in-depth root pin asserting the quote's PCK certificate chain roots at the
//!      embedded `Intel SGX Root CA` (`44A0196B...`).
//!    - Runs full Intel DCAP verification against pre-fetched [`QuoteCollateralV3`] (PCK X.509
//!      chain, PCK CRL & Root CA CRL revocation, FMSPC extraction, TCB info signature & TCB
//!      level, QE identity signature & QE report, attestation key binding, quote ECDSA-P256 sig).
//!    - Enforces TD 1.5 `MR_SERVICETD` pinning (default: all-zeroes / no service TD).
//!    - Reports `TcbStatus::MetPolicy` or `TcbStatus::BelowPolicy`.
//!
//! 2. **Chain-only cryptographic verification ([`verify_tdx_chain_only`]):**
//!    - Used when verifying against custom/test anchors or offline real quotes without PCCS
//!      collateral (refused if [`crate::VerifyPolicy::require_tdx_collateral`] is set).
//!    - Verifies quote version 4, its header, TD debug bit, PCK X.509 chain to pinned anchors, any configured
//!      Intel DER CRLs, PCK leaf ECDSA-P256 signature over the 384-byte QE report, the QE's
//!      identity (Intel `TD_QE` `MRSIGNER`, `ISVPRODID = 2`, `ATTRIBUTES.DEBUG` clear), SHA-256
//!      binding of `AK || qe_auth` in `QE_REPORT.REPORTDATA`, and AK ECDSA-P256 signature over
//!      `header || TD_body`.
//!    - The QE identity pin matters: the PCE signs a report for any enclave holding
//!      `PROVISIONKEY`, so without it a host-chosen (or debug-mode) enclave could certify its own
//!      attestation key and forge TD quotes. Full collateral mode gets the same check from
//!      Intel's signed QE identity.
//!    - Extracts FMSPC from the PCK leaf SGX extension when present and reports
//!      `TcbStatus::CollateralNotProvided`.

use std::collections::BTreeSet;

use dcap_qvl::quote::Quote;
pub use dcap_qvl::QuoteCollateralV3;
use sha2::{Digest, Sha256, Sha384};
use thiserror::Error;
use x509_parser::prelude::ASN1Time;

use crate::types::TcbStatus;
use crate::x509_chain::{self, p256_key, parse_cert, pem_cert_to_der, pem_certs};

/// TDX TEE type in DCAP quote headers (`0x00000081`).
pub const TEE_TYPE_TDX: u32 = 0x0000_0081;
pub(crate) const INTEL_QE_VENDOR: [u8; 16] = [
    0x93, 0x9a, 0x72, 0x33, 0xf7, 0x9c, 0x4c, 0xa9,
    0x94, 0x0a, 0x0d, 0xb3, 0x95, 0x7f, 0x06, 0x07,
];

/// Embedded Intel SGX Provisioning Certification Root CA (PEM).
pub const INTEL_SGX_ROOT_CA_PEM: &str = include_str!("roots/intel_sgx_root_ca.pem");

/// SHA-256 fingerprint of the DER of [`INTEL_SGX_ROOT_CA_PEM`].
pub const INTEL_SGX_ROOT_CA_SHA256: [u8; 32] = [
    0x44, 0xA0, 0x19, 0x6B, 0x2B, 0x99, 0xF8, 0x89, 0xB8, 0xE1, 0x49, 0xE9, 0x5B, 0x80, 0x7A, 0x35,
    0x0E, 0x74, 0x24, 0x96, 0x43, 0x99, 0xE8, 0x85, 0xA7, 0xCB, 0xB8, 0xCC, 0xFA, 0xB6, 0x74, 0xD3,
];

/// Default strict accepted DCAP TCB status.
pub const DEFAULT_ACCEPTED_STATUS: &str = "UpToDate";

/// Length of a TDX measurement register (`MRTD`, `RTMR0..3`, `MR_SERVICETD`).
pub const MR_LEN: usize = 48;

/// All-zeroes `MR_SERVICETD`: no service TD is bound.
pub const NO_SERVICE_TD: [u8; MR_LEN] = [0u8; MR_LEN];

pub(crate) const TDX_HEADER_LEN: usize = 48;
pub(crate) const TDX_BODY_LEN: usize = 584;
pub(crate) const TDX_SIGNED_LEN: usize = TDX_HEADER_LEN + TDX_BODY_LEN;
pub(crate) const TDX_BODY_OFF_MRSEAM: usize = 16;
pub(crate) const TDX_BODY_OFF_MRSIGNERSEAM: usize = 64;
pub(crate) const TDX_BODY_OFF_SEAMATTRIBUTES: usize = 112;
pub(crate) const TDX_BODY_OFF_TD_ATTRIBUTES: usize = 120;
pub(crate) const TDX_BODY_OFF_MRTD: usize = 136;
pub(crate) const TDX_BODY_OFF_RTMR0: usize = 328;
pub(crate) const TDX_BODY_OFF_RTMR1: usize = 376;
pub(crate) const TDX_BODY_OFF_RTMR2: usize = 424;
pub(crate) const TDX_BODY_OFF_RTMR3: usize = 472;
pub(crate) const TDX_BODY_OFF_REPORTDATA: usize = 520;
pub(crate) const QE_REPORT_LEN: usize = 384;
pub(crate) const QE_REPORT_OFF_REPORTDATA: usize = 320;
pub(crate) const QE_REPORT_OFF_ATTRIBUTES: usize = 48;
pub(crate) const QE_REPORT_OFF_MRSIGNER: usize = 128;
pub(crate) const QE_REPORT_OFF_ISVPRODID: usize = 256;
/// SGX `ATTRIBUTES.FLAGS` bit 1: the enclave runs in debug mode (host can read its memory).
const SGX_ATTR_DEBUG: u8 = 0x02;

/// `MRSIGNER` of Intel's TDX Quoting Enclave (`TD_QE` QE identity, Intel PCS).
pub const TD_QE_MRSIGNER: [u8; 32] = [
    0xDC, 0x9E, 0x2A, 0x7C, 0x6F, 0x94, 0x8F, 0x17, 0x47, 0x4E, 0x34, 0xA7, 0xFC, 0x43, 0xED, 0x03,
    0x0F, 0x7C, 0x15, 0x63, 0xF1, 0xBA, 0xBD, 0xDF, 0x63, 0x40, 0xC8, 0x2E, 0x0E, 0x54, 0xA8, 0xC5,
];
/// `ISVPRODID` of Intel's TDX Quoting Enclave (`TD_QE` QE identity, Intel PCS).
pub const TD_QE_ISVPRODID: u16 = 2;
pub(crate) const CERT_TYPE_QE_REPORT: u16 = 6;
pub(crate) const CERT_TYPE_PCK_CHAIN: u16 = 5;

/// Return the embedded Intel SGX Root CA DER bytes.
pub fn intel_sgx_root_ca_der() -> Vec<u8> {
    pem_cert_to_der(INTEL_SGX_ROOT_CA_PEM, "Intel SGX Root CA")
        .expect("embedded Intel SGX Root CA PEM is valid")
}

/// Parse an Intel PCS/PCCS collateral bundle and reject missing signed payloads or revocation
/// material before it reaches a verifier. `dcap-qvl` subsequently verifies the TCB-info and
/// QE-identity signatures, issuer chains, FMSPC binding, and all validity windows for each quote.
pub fn parse_collateral_json(json: &str) -> Result<QuoteCollateralV3, String> {
    let collateral: QuoteCollateralV3 =
        serde_json::from_str(json).map_err(|e| format!("collateral JSON parse: {e}"))?;
    for (name, value) in [
        ("pck_crl_issuer_chain", &collateral.pck_crl_issuer_chain),
        ("tcb_info_issuer_chain", &collateral.tcb_info_issuer_chain),
        ("tcb_info", &collateral.tcb_info),
        ("qe_identity_issuer_chain", &collateral.qe_identity_issuer_chain),
        ("qe_identity", &collateral.qe_identity),
    ] {
        if value.trim().is_empty() {
            return Err(format!("collateral field {name} is empty"));
        }
    }
    for (name, payload) in [
        ("tcb_info", &collateral.tcb_info),
        ("qe_identity", &collateral.qe_identity),
    ] {
        serde_json::from_str::<serde_json::Value>(payload)
            .map_err(|e| format!("collateral {name} payload is not JSON: {e}"))?;
    }
    for (name, value) in [
        ("root_ca_crl", &collateral.root_ca_crl),
        ("pck_crl", &collateral.pck_crl),
        ("tcb_info_signature", &collateral.tcb_info_signature),
        ("qe_identity_signature", &collateral.qe_identity_signature),
    ] {
        if value.is_empty() {
            return Err(format!("collateral field {name} is empty"));
        }
    }
    Ok(collateral)
}

/// Errors produced during Intel TDX DCAP v4 verification.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum TdxError {
    #[error("TDX quote parse: {0}")]
    Parse(String),
    #[error("chain does not end at a pinned root")]
    UnpinnedRoot,
    #[error("TDX PCK certificate chain: {0}")]
    CertChain(String),
    #[error("TDX CRL check: {0}")]
    Crl(String),
    #[error("no Intel CRL covering the {0} certificate is configured")]
    MissingCrl(&'static str),
    #[error("TDX signature verification failed: {0}")]
    Signature(String),
    #[error("TD attributes permit debugging; refused")]
    DebugTd,
    #[error("TD 1.5 MR_SERVICETD {0} is not in the accepted service-TD set")]
    UnpinnedServiceTd(String),
    #[error("DCAP collateral verification failed: {0}")]
    DcapVerify(String),
    #[error("QE report is not from Intel's TDX Quoting Enclave: {0}")]
    UntrustedQe(String),
    #[error("TD attributes refused: {0}")]
    TdAttributes(String),
    #[error("TDX module is not a production Intel-signed module: {0}")]
    UntrustedSeam(String),
}

/// What chain-only mode can still say about the TD and the TDX module that launched it,
/// without Intel's TCB info: the checks `dcap-qvl` applies to a `TD10` report body, plus the
/// module identity fields that are fixed for every production Intel module.
///
/// - `TD_ATTRIBUTES`: bits 7:1 (`TUD`), 27:8, 29 and 62:32 are reserved and must be zero, and
///   bit 28 (`SEPT_VE_DISABLE`) must be set, or the host can inject `#VE` on guest page faults.
/// - `MRSIGNERSEAM` is all zero for a module signed by Intel; `SEAMATTRIBUTES` is all zero for a
///   production module; `MRSEAM` is the module's measurement and is never zero.
///
/// The module's `TEE_TCB_SVN` and whether `MRSEAM` is a current module are in Intel's TCB
/// info, which this mode does not have.
fn check_td_body_chain_only(body: &[u8]) -> Result<(), TdxError> {
    let attrs = &body[TDX_BODY_OFF_TD_ATTRIBUTES..TDX_BODY_OFF_TD_ATTRIBUTES + 8];
    let reserved = attrs[0] & !0x01 != 0
        || attrs[1] != 0
        || attrs[2] != 0
        || attrs[3] & 0x2F != 0
        || attrs[4] != 0
        || attrs[5] != 0
        || attrs[6] != 0
        || attrs[7] & 0x7F != 0;
    if reserved {
        return Err(TdxError::TdAttributes(format!(
            "reserved bits are set in {}",
            hex::encode(attrs)
        )));
    }
    if attrs[3] & 0x10 == 0 {
        return Err(TdxError::TdAttributes("SEPT_VE_DISABLE is not set".into()));
    }
    let mr_signer_seam = &body[TDX_BODY_OFF_MRSIGNERSEAM..TDX_BODY_OFF_MRSIGNERSEAM + MR_LEN];
    if mr_signer_seam.iter().any(|&b| b != 0) {
        return Err(TdxError::UntrustedSeam(format!(
            "MRSIGNERSEAM {} is not Intel's (all zero)",
            hex::encode(mr_signer_seam)
        )));
    }
    let seam_attributes = &body[TDX_BODY_OFF_SEAMATTRIBUTES..TDX_BODY_OFF_SEAMATTRIBUTES + 8];
    if seam_attributes.iter().any(|&b| b != 0) {
        return Err(TdxError::UntrustedSeam(format!(
            "SEAMATTRIBUTES {} is not zero",
            hex::encode(seam_attributes)
        )));
    }
    if body[TDX_BODY_OFF_MRSEAM..TDX_BODY_OFF_MRSEAM + MR_LEN].iter().all(|&b| b == 0) {
        return Err(TdxError::UntrustedSeam("MRSEAM is all zero".into()));
    }
    Ok(())
}

/// Refuse a PCK-signed QE report unless it comes from a production (non-debug) Intel `TD_QE`.
fn check_td_qe_identity(qe_report: &[u8]) -> Result<(), TdxError> {
    if qe_report[QE_REPORT_OFF_ATTRIBUTES] & SGX_ATTR_DEBUG != 0 {
        return Err(TdxError::UntrustedQe("QE runs in debug mode".into()));
    }
    let mrsigner = &qe_report[QE_REPORT_OFF_MRSIGNER..QE_REPORT_OFF_MRSIGNER + 32];
    if mrsigner != TD_QE_MRSIGNER {
        return Err(TdxError::UntrustedQe(format!(
            "MRSIGNER {} is not Intel TD_QE",
            hex::encode(mrsigner)
        )));
    }
    let prod = u16::from_le_bytes([
        qe_report[QE_REPORT_OFF_ISVPRODID],
        qe_report[QE_REPORT_OFF_ISVPRODID + 1],
    ]);
    if prod != TD_QE_ISVPRODID {
        return Err(TdxError::UntrustedQe(format!(
            "ISVPRODID {prod} is not {TD_QE_ISVPRODID}"
        )));
    }
    Ok(())
}

/// Verified Intel TDX quote registers, `report_data`, FMSPC, and TCB verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TdxVerifiedReport {
    /// All that was booted: [`fold_tdx_measurement`] of `MRTD` and `RTMR0` to `RTMR2`.
    pub measurement: [u8; MR_LEN],
    /// Full 64-byte TD `REPORTDATA`.
    pub report_data: [u8; 64],
    pub mr_td: [u8; MR_LEN],
    pub rt_mr0: [u8; MR_LEN],
    pub rt_mr1: [u8; MR_LEN],
    pub rt_mr2: [u8; MR_LEN],
    /// Runtime/event-log register (carried for inspection, never gated in folded measurement).
    pub rt_mr3: [u8; MR_LEN],
    /// 6-byte FMSPC extracted from the PCK leaf certificate's Intel SGX extension, when present.
    pub fmspc: Option<[u8; 6]>,
    /// DCAP TCB status (`"UpToDate"`, `"OutOfDate"`, ..., or `"CollateralNotProvided"`).
    pub status: String,
    /// Intel advisory IDs attached to the DCAP TCB status.
    pub advisory_ids: Vec<String>,
    /// Outcome of the platform TCB evaluation.
    pub tcb: TcbStatus,
    /// TD 1.5 `MR_SERVICETD` (`None` for TD 1.0).
    pub mr_servicetd: Option<[u8; MR_LEN]>,
    /// TD 1.5 `TEE_TCB_SVN_2` (`None` for TD 1.0).
    pub tee_tcb_svn2: Option<[u8; 16]>,
}

impl TdxVerifiedReport {
    /// First 32 bytes of `report_data`.
    pub fn report_data_32(&self) -> [u8; 32] {
        let mut r = [0u8; 32];
        r.copy_from_slice(&self.report_data[..32]);
        r
    }
}

/// `SHA-384(MRTD || RTMR0 || RTMR1 || RTMR2)`: what a trust domain booted. `MRTD` alone is its initial memory,
/// in practice the virtual firmware; the kernel, its command line and the initial disk are in `RTMR1` and `RTMR2`.
/// `RTMR3` is not in it. Software extends that register after boot, and launchers of containers put the
/// application there: whoever relies on such a launcher checks [`TdxVerifiedReport::rt_mr3`] too.
pub fn fold_tdx_measurement(
    mr_td: &[u8; MR_LEN],
    rt_mr0: &[u8; MR_LEN],
    rt_mr1: &[u8; MR_LEN],
    rt_mr2: &[u8; MR_LEN],
) -> [u8; MR_LEN] {
    let mut h = Sha384::new();
    h.update(mr_td);
    h.update(rt_mr0);
    h.update(rt_mr1);
    h.update(rt_mr2);
    h.finalize().into()
}

/// Check the TD 1.5 service-TD gate: TD 1.0 (`None`) passes; TD 1.5 passes iff `mr_servicetd` is
/// in `accepted`.
pub fn service_td_ok(
    accepted: &BTreeSet<[u8; MR_LEN]>,
    mr_servicetd: Option<&[u8; MR_LEN]>,
) -> bool {
    match mr_servicetd {
        None => true,
        Some(mr) => accepted.contains(mr),
    }
}

/// Assert that a PEM PCK certificate chain contains a self-signed root whose DER SHA-256 equals
/// [`INTEL_SGX_ROOT_CA_SHA256`] and no other self-signed root.
pub fn check_pck_chain_roots_at_pinned(cert_chain_pem: &[u8]) -> Result<(), TdxError> {
    let ders = pem_certs(cert_chain_pem).map_err(TdxError::CertChain)?;
    if ders.is_empty() {
        return Err(TdxError::CertChain("empty PCK certificate chain".into()));
    }
    if ders.len() > x509_chain::MAX_CHAIN_LEN {
        return Err(TdxError::CertChain(format!(
            "PCK chain length {} exceeds maximum {}",
            ders.len(),
            x509_chain::MAX_CHAIN_LEN
        )));
    }
    let last_idx = ders.len() - 1;
    let mut found_pinned = false;
    for (i, der) in ders.iter().enumerate() {
        let cert = parse_cert(der).map_err(TdxError::CertChain)?;
        if cert.issuer() == cert.subject() {
            let fp: [u8; 32] = Sha256::digest(der).into();
            if i == last_idx && fp == INTEL_SGX_ROOT_CA_SHA256 {
                found_pinned = true;
            } else {
                return Err(TdxError::UnpinnedRoot);
            }
        }
    }
    if !found_pinned {
        return Err(TdxError::UnpinnedRoot);
    }
    Ok(())
}

fn map_crl_error(e: x509_chain::CrlError) -> TdxError {
    match e {
        x509_chain::CrlError::Missing { cert } => TdxError::MissingCrl(cert),
        other => TdxError::Crl(other.to_string()),
    }
}

/// Verify Intel DER CRLs against a quote's embedded PCK PEM chain at `at_unix`, requiring both
/// PCK-CA and root-CA coverage when `require_crl` is set.
pub(crate) fn verify_intel_crls_for_quote(
    quote_bytes: &[u8],
    crls: &[Vec<u8>],
    at_unix: i64,
    require_crl: bool,
) -> Result<(), TdxError> {
    if crls.is_empty() && !require_crl {
        return Ok(());
    }
    let quote = Quote::parse(quote_bytes).map_err(|e| TdxError::Parse(e.to_string()))?;
    let cert_chain_pem = quote
        .raw_cert_chain()
        .map_err(|e| TdxError::CertChain(format!("PCK cert chain (cert_type 5): {e}")))?;
    let chain_der = pem_certs(cert_chain_pem).map_err(TdxError::CertChain)?;
    verify_pck_chain_crls(&chain_der, crls, at_unix, require_crl)
}

/// Verify Intel DER CRLs against the certificates of a PCK chain (leaf first, root last).
fn verify_pck_chain_crls(
    chain_der: &[Vec<u8>],
    crls: &[Vec<u8>],
    at_unix: i64,
    require_crl: bool,
) -> Result<(), TdxError> {
    if crls.is_empty() && !require_crl {
        return Ok(());
    }
    let at = ASN1Time::from_timestamp(at_unix)
        .map_err(|e| TdxError::Parse(format!("verification time: {e}")))?;
    let parsed: Vec<_> = chain_der
        .iter()
        .map(|d| parse_cert(d))
        .collect::<Result<Vec<_>, _>>()
        .map_err(TdxError::CertChain)?;
    let named: Vec<(&'static str, _)> = parsed
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let name = if i == 0 {
                "PCK leaf"
            } else if i + 1 == parsed.len() {
                "Intel Root CA"
            } else {
                "Intel PCK CA"
            };
            (name, c)
        })
        .collect();
    x509_chain::verify_crls_against_chain(crls, &named, at, require_crl)
        .map_err(map_crl_error)?;
    Ok(())
}

/// Full Intel TDX DCAP v4 verifier using pre-fetched Intel collateral (`QuoteCollateralV3`).
pub struct TdxVerifier {
    collateral: QuoteCollateralV3,
    accepted_statuses: BTreeSet<String>,
    accepted_service_tds: BTreeSet<[u8; MR_LEN]>,
    allow_debug: bool,
}

impl TdxVerifier {
    /// Strict verifier over pre-fetched `collateral`: accepts only `"UpToDate"` TCB status,
    /// refuses debug TDs, and refuses any bound TD 1.5 service TD.
    pub fn new(collateral: QuoteCollateralV3) -> TdxVerifier {
        let mut accepted_statuses = BTreeSet::new();
        accepted_statuses.insert(DEFAULT_ACCEPTED_STATUS.to_string());
        let mut accepted_service_tds = BTreeSet::new();
        accepted_service_tds.insert(NO_SERVICE_TD);
        TdxVerifier {
            collateral,
            accepted_statuses,
            accepted_service_tds,
            allow_debug: false,
        }
    }

    pub fn from_collateral_json(json: &str) -> Result<TdxVerifier, String> {
        Ok(TdxVerifier::new(parse_collateral_json(json)?))
    }

    pub fn with_accepted_statuses<I, S>(mut self, statuses: I) -> TdxVerifier
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.accepted_statuses = statuses.into_iter().map(Into::into).collect();
        self
    }

    pub fn accepting_sw_hardening_needed(self) -> TdxVerifier {
        self.with_accepted_statuses(["UpToDate", "SWHardeningNeeded"])
    }

    pub fn with_accepted_service_tds<I>(mut self, mrs: I) -> TdxVerifier
    where
        I: IntoIterator<Item = [u8; MR_LEN]>,
    {
        self.accepted_service_tds = mrs.into_iter().collect();
        self
    }

    pub fn allow_debug_tds_insecure(mut self) -> TdxVerifier {
        self.allow_debug = true;
        self
    }

    pub fn accepted_statuses(&self) -> &BTreeSet<String> {
        &self.accepted_statuses
    }

    /// Run full DCAP verification at `now_secs` (bounding PCK chain, CRL, and collateral validity
    /// windows).
    pub fn verify_tdx_core(
        &self,
        quote_bytes: &[u8],
        now_secs: u64,
    ) -> Result<TdxVerifiedReport, TdxError> {
        let quote = Quote::parse(quote_bytes).map_err(|e| TdxError::Parse(e.to_string()))?;
        if quote.header.version != 4 && quote.header.version != 5 {
            return Err(TdxError::Parse(format!(
                "unsupported TDX quote version {} (want 4 or 5)",
                quote.header.version
            )));
        }
        if quote.header.attestation_key_type != 2 {
            return Err(TdxError::Parse(format!(
                "unsupported attestation key type {} (want 2 = ECDSA-P256)",
                quote.header.attestation_key_type
            )));
        }
        if quote.header.tee_type != TEE_TYPE_TDX {
            return Err(TdxError::Parse(format!(
                "not a TDX quote: tee_type=0x{:x} (want 0x{:x})",
                quote.header.tee_type, TEE_TYPE_TDX
            )));
        }

        let td_pre = quote
            .report
            .as_td10()
            .ok_or_else(|| TdxError::Parse("quote does not carry a TDX TD report".into()))?;
        if (td_pre.td_attributes[0] & 1) != 0 && !self.allow_debug {
            return Err(TdxError::DebugTd);
        }

        // Defense-in-depth root pin against embedded Intel SGX Root CA.
        let cert_chain_pem = quote
            .raw_cert_chain()
            .map_err(|e| TdxError::CertChain(format!("PCK cert chain (cert_type 5): {e}")))?;
        check_pck_chain_roots_at_pinned(cert_chain_pem)?;

        let fmspc = dcap_qvl::intel::quote_fmspc(&quote).ok();

        // Full DCAP cryptographic + collateral verification (PCK chain -> Intel root, PCK & Root
        // CRLs, FMSPC -> TCB info & signature, QE identity & signature, QE report sig, AK binding,
        // quote sig).
        let verified = dcap_qvl::verify::verify(quote_bytes, &self.collateral, now_secs)
            .map_err(|e| TdxError::DcapVerify(format!("{e:#}")))?;

        let td = verified
            .report
            .as_td10()
            .ok_or_else(|| TdxError::Parse("verified quote is not a TDX TD report".into()))?;
        if (td.td_attributes[0] & 1) != 0 && !self.allow_debug {
            return Err(TdxError::DebugTd);
        }

        let td15 = verified.report.as_td15();
        let mr_servicetd = td15.map(|r| r.mr_service_td);
        let tee_tcb_svn2 = td15.map(|r| r.tee_tcb_svn2);
        if !service_td_ok(&self.accepted_service_tds, mr_servicetd.as_ref()) {
            return Err(TdxError::UnpinnedServiceTd(hex::encode(
                mr_servicetd.unwrap_or(NO_SERVICE_TD),
            )));
        }

        let tcb = if self.accepted_statuses.contains(&verified.status) {
            TcbStatus::MetPolicy
        } else {
            TcbStatus::BelowPolicy
        };

        let measurement =
            fold_tdx_measurement(&td.mr_td, &td.rt_mr0, &td.rt_mr1, &td.rt_mr2);

        Ok(TdxVerifiedReport {
            measurement,
            report_data: td.report_data,
            mr_td: td.mr_td,
            rt_mr0: td.rt_mr0,
            rt_mr1: td.rt_mr1,
            rt_mr2: td.rt_mr2,
            rt_mr3: td.rt_mr3,
            fmspc,
            status: verified.status,
            advisory_ids: verified.advisory_ids,
            tcb,
            mr_servicetd,
            tee_tcb_svn2,
        })
    }
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], TdxError> {
        if self.0.len() < n {
            return Err(TdxError::Parse("quote truncated".into()));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u16(&mut self) -> Result<u16, TdxError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().expect("2 bytes")))
    }
    fn u32(&mut self) -> Result<u32, TdxError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("4 bytes")))
    }
}

fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(b[off..off + 4].try_into().expect("4 bytes"))
}

/// Cryptographic TDX DCAP v4 quote + PCK X.509 chain + CRL verification without Intel PCS TCB
/// collateral.
///
/// Verifies header, TD debug attribute, reserved `TD_ATTRIBUTES` bits and `SEPT_VE_DISABLE`,
/// the TDX module's `MRSIGNERSEAM` / `SEAMATTRIBUTES` / `MRSEAM`, PCK chain against `anchors` at
/// `at_unix`, any configured
/// DER CRLs in `crls`, QE report ECDSA-P256 signature under the PCK leaf, SHA-256 attestation key
/// binding in `QE_REPORT.REPORTDATA`, and quote ECDSA-P256 signature under the attestation key.
/// The report's status is `TcbStatus::CollateralNotProvided`.
pub fn verify_tdx_chain_only(
    quote: &[u8],
    anchors: &[Vec<u8>],
    crls: &[Vec<u8>],
    allow_debug: bool,
    at_unix: i64,
) -> Result<TdxVerifiedReport, TdxError> {
    verify_tdx_chain(quote, anchors, crls, false, allow_debug, at_unix)
}

/// [`verify_tdx_chain_only`], refusing unless `crls` cover the PCK CA and the PCK leaf when
/// `require_crl` is set.
pub(crate) fn verify_tdx_chain(
    quote: &[u8],
    anchors: &[Vec<u8>],
    crls: &[Vec<u8>],
    require_crl: bool,
    allow_debug: bool,
    at_unix: i64,
) -> Result<TdxVerifiedReport, TdxError> {
    use p256::ecdsa::signature::Verifier;

    if anchors.is_empty() {
        return Err(TdxError::CertChain(
            "no pinned Intel root certificates configured".into(),
        ));
    }
    if quote.len() < TDX_SIGNED_LEN + 4 {
        return Err(TdxError::Parse("quote truncated".into()));
    }
    if u16::from_le_bytes([quote[0], quote[1]]) != 4 {
        return Err(TdxError::Parse("quote version is not 4".into()));
    }
    if u16::from_le_bytes([quote[2], quote[3]]) != 2 {
        return Err(TdxError::Parse(
            "attestation key type is not ECDSA P-256".into(),
        ));
    }
    if rd_u32(quote, 4) != TEE_TYPE_TDX {
        return Err(TdxError::Parse("not a TDX quote".into()));
    }

    if quote[12..28] != INTEL_QE_VENDOR {
        return Err(TdxError::Parse("unexpected QE vendor".into()));
    }

    let body = &quote[TDX_HEADER_LEN..TDX_SIGNED_LEN];
    if (body[TDX_BODY_OFF_TD_ATTRIBUTES] & 1) != 0 && !allow_debug {
        return Err(TdxError::DebugTd);
    }
    check_td_body_chain_only(body)?;

    let mut c = Cursor(&quote[TDX_SIGNED_LEN..]);
    let sig_len = c.u32()? as usize;
    let sig_slice = c.take(sig_len)?;
    // Real TDX kernel quote buffers (e.g. configfs-tsm / /dev/tdx_guest) may carry trailing
    // zero padding after sig_len; refuse any non-zero trailing bytes.
    if c.0.iter().any(|&b| b != 0) {
        return Err(TdxError::Parse(
            "non-zero trailing bytes after TDX signature data".into(),
        ));
    }

    let mut sc = Cursor(sig_slice);
    let quote_sig = sc.take(64)?;
    let ak = sc.take(64)?;
    if sc.u16()? != CERT_TYPE_QE_REPORT {
        return Err(TdxError::Parse(
            "certification data is not a QE report (type 6)".into(),
        ));
    }
    let qe_len = sc.u32()? as usize;
    let qe_slice = sc.take(qe_len)?;
    if !sc.0.is_empty() {
        return Err(TdxError::Parse(
            "trailing bytes inside TDX signature data".into(),
        ));
    }
    let mut q = Cursor(qe_slice);
    let qe_report = q.take(QE_REPORT_LEN)?;
    let qe_sig = q.take(64)?;
    let auth_len = q.u16()? as usize;
    let auth = q.take(auth_len)?;
    if q.u16()? != CERT_TYPE_PCK_CHAIN {
        return Err(TdxError::Parse(
            "PCK certificate chain (type 5) is missing".into(),
        ));
    }
    let chain_len = q.u32()? as usize;
    let chain_pem = q.take(chain_len)?;
    if !q.0.is_empty() {
        return Err(TdxError::Parse(
            "trailing bytes inside TDX QE certification data".into(),
        ));
    }

    let chain_der = pem_certs(chain_pem).map_err(TdxError::CertChain)?;
    let chain_refs: Vec<&[u8]> = chain_der.iter().map(|d| d.as_slice()).collect();
    x509_chain::verify_chain(&chain_refs, anchors, at_unix).map_err(|e| {
        if e == "chain does not end at a pinned root" {
            TdxError::UnpinnedRoot
        } else {
            TdxError::CertChain(e)
        }
    })?;

    verify_pck_chain_crls(&chain_der, crls, at_unix, require_crl)?;

    let pck = parse_cert(&chain_der[0]).map_err(TdxError::CertChain)?;
    x509_chain::check_end_entity_signing_leaf(&pck).map_err(TdxError::CertChain)?;
    let fmspc = dcap_qvl::intel::parse_pck_extension(&chain_der[0])
        .ok()
        .map(|ext| ext.fmspc);

    let qe_sig = p256::ecdsa::Signature::from_slice(qe_sig)
        .map_err(|e| TdxError::Signature(format!("QE signature decode: {e}")))?;
    p256_key(&pck)
        .map_err(TdxError::Signature)?
        .verify(qe_report, &qe_sig)
        .map_err(|e| TdxError::Signature(format!("QE report signature: {e}")))?;
    check_td_qe_identity(qe_report)?;

    let mut h = Sha256::new();
    h.update(ak);
    h.update(auth);
    let bound = &qe_report[QE_REPORT_OFF_REPORTDATA..QE_REPORT_OFF_REPORTDATA + 32];
    let bound_pad = &qe_report[QE_REPORT_OFF_REPORTDATA + 32..QE_REPORT_OFF_REPORTDATA + 64];
    if h.finalize().as_slice() != bound || bound_pad.iter().any(|&b| b != 0) {
        return Err(TdxError::Signature(
            "attestation key is not bound by the QE report".into(),
        ));
    }

    let mut sec1 = [0u8; 65];
    sec1[0] = 0x04;
    sec1[1..].copy_from_slice(ak);
    let ak_key = p256::ecdsa::VerifyingKey::from_sec1_bytes(&sec1)
        .map_err(|e| TdxError::Signature(format!("attestation key: {e}")))?;
    let quote_sig = p256::ecdsa::Signature::from_slice(quote_sig)
        .map_err(|e| TdxError::Signature(format!("quote signature decode: {e}")))?;
    ak_key
        .verify(&quote[..TDX_SIGNED_LEN], &quote_sig)
        .map_err(|e| TdxError::Signature(format!("quote signature: {e}")))?;

    let mr_td: [u8; MR_LEN] = body[TDX_BODY_OFF_MRTD..TDX_BODY_OFF_MRTD + MR_LEN]
        .try_into()
        .expect("48");
    let rt_mr0: [u8; MR_LEN] = body[TDX_BODY_OFF_RTMR0..TDX_BODY_OFF_RTMR0 + MR_LEN]
        .try_into()
        .expect("48");
    let rt_mr1: [u8; MR_LEN] = body[TDX_BODY_OFF_RTMR1..TDX_BODY_OFF_RTMR1 + MR_LEN]
        .try_into()
        .expect("48");
    let rt_mr2: [u8; MR_LEN] = body[TDX_BODY_OFF_RTMR2..TDX_BODY_OFF_RTMR2 + MR_LEN]
        .try_into()
        .expect("48");
    let rt_mr3: [u8; MR_LEN] = body[TDX_BODY_OFF_RTMR3..TDX_BODY_OFF_RTMR3 + MR_LEN]
        .try_into()
        .expect("48");
    let report_data: [u8; 64] = body[TDX_BODY_OFF_REPORTDATA..TDX_BODY_OFF_REPORTDATA + 64]
        .try_into()
        .expect("64");

    Ok(TdxVerifiedReport {
        measurement: fold_tdx_measurement(&mr_td, &rt_mr0, &rt_mr1, &rt_mr2),
        report_data,
        mr_td,
        rt_mr0,
        rt_mr1,
        rt_mr2,
        rt_mr3,
        fmspc,
        status: "CollateralNotProvided".to_string(),
        advisory_ids: Vec::new(),
        tcb: TcbStatus::CollateralNotProvided,
        mr_servicetd: None,
        tee_tcb_svn2: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_intel_root_fingerprint_matches_embedded_pem() {
        let der = intel_sgx_root_ca_der();
        let fp: [u8; 32] = Sha256::digest(&der).into();
        assert_eq!(fp, INTEL_SGX_ROOT_CA_SHA256);
    }

    #[test]
    fn td15_service_td_gate_is_fail_closed() {
        let mut strict = BTreeSet::new();
        strict.insert(NO_SERVICE_TD);
        let migration_td = [0x5Au8; MR_LEN];
        assert!(service_td_ok(&strict, None));
        assert!(service_td_ok(&strict, Some(&NO_SERVICE_TD)));
        assert!(!service_td_ok(&strict, Some(&migration_td)));
        strict.insert(migration_td);
        assert!(service_td_ok(&strict, Some(&migration_td)));
        assert!(!service_td_ok(&strict, Some(&[0x11u8; MR_LEN])));
    }

    /// Chain-only mode must refuse a PCK-signed QE report from a debug-mode QE or from any
    /// enclave that is not Intel's `TD_QE`, since such an enclave can certify an attacker key.
    #[test]
    fn chain_only_refuses_untrusted_or_debug_quoting_enclave() {
        use crate::synthetic;
        use p256::ecdsa::signature::Signer;
        use p256::pkcs8::DecodePrivateKey;

        let pki = synthetic::pki(&rcgen::PKCS_ECDSA_P256_SHA256, "tdx-qe", false);
        let anchors = vec![pki.root.clone()];
        let quote = synthetic::tdx_quote(&pki, [3u8; 48], [4u8; 64]);
        let now = 1_800_000_000i64;
        verify_tdx_chain_only(&quote, &anchors, &[], false, now).expect("honest TD_QE verifies");

        for offset in [12, 27] {
            let mut wrong_vendor = quote.clone();
            wrong_vendor[offset] ^= 1;
            assert!(matches!(
                verify_tdx_chain_only(&wrong_vendor, &anchors, &[], false, now),
                Err(TdxError::Parse(detail)) if detail == "unexpected QE vendor"
            ));
        }

        let qe_off = TDX_SIGNED_LEN + 4 + 64 + 64 + 2 + 4;
        let pck = p256::ecdsa::SigningKey::from_pkcs8_der(&pki.leaf_key).unwrap();
        let resign = |edit: &dyn Fn(&mut [u8])| {
            let mut q = quote.clone();
            edit(&mut q[qe_off..qe_off + QE_REPORT_LEN]);
            let sig: p256::ecdsa::Signature = pck.sign(&q[qe_off..qe_off + QE_REPORT_LEN]);
            q[qe_off + QE_REPORT_LEN..qe_off + QE_REPORT_LEN + 64].copy_from_slice(&sig.to_bytes());
            q
        };
        let debug_qe = resign(&|r| r[QE_REPORT_OFF_ATTRIBUTES] |= SGX_ATTR_DEBUG);
        let rogue_signer = resign(&|r| r[QE_REPORT_OFF_MRSIGNER] ^= 0xFF);
        let sgx_qe = resign(&|r| r[QE_REPORT_OFF_ISVPRODID] = 1);
        for bad in [debug_qe, rogue_signer, sgx_qe] {
            assert!(matches!(
                verify_tdx_chain_only(&bad, &anchors, &[], false, now),
                Err(TdxError::UntrustedQe(_))
            ));
        }
    }

    /// Chain-only mode applies the TD attribute and TDX module identity checks collateral mode
    /// gets from `dcap-qvl`. Every quote here is correctly signed: only the policy refuses it.
    #[test]
    fn chain_only_refuses_reserved_td_attributes_sept_ve_and_foreign_seam() {
        use crate::synthetic;

        let pki = synthetic::pki(&rcgen::PKCS_ECDSA_P256_SHA256, "tdx-seam", false);
        let anchors = vec![pki.root.clone()];
        let now = 1_800_000_000i64;
        let quote = |edit: &dyn Fn(&mut [u8])| {
            synthetic::tdx_quote_with(&pki, [3u8; 48], [4u8; 64], |body| edit(body))
        };
        let verify = |q: &[u8], allow_debug| verify_tdx_chain_only(q, &anchors, &[], allow_debug, now);
        let attrs = TDX_BODY_OFF_TD_ATTRIBUTES;

        verify(&quote(&|_| {}), false).expect("a production TD verifies");
        // PKS (bit 30), KL (bit 31) and PERFMON (bit 63) are defined bits, not reserved ones.
        verify(&quote(&|b| b[attrs + 3] |= 0xC0), false).expect("PKS and KL are allowed");
        verify(&quote(&|b| b[attrs + 7] |= 0x80), false).expect("PERFMON is allowed");

        assert!(matches!(
            verify(&quote(&|b| b[attrs + 3] &= !0x10), false),
            Err(TdxError::TdAttributes(why)) if why.contains("SEPT_VE_DISABLE")
        ));
        let reserved: [(usize, u8); 8] = [
            (0, 0x02),
            (0, 0x80),
            (1, 0x01),
            (2, 0x80),
            (3, 0x01),
            (3, 0x20),
            (4, 0x01),
            (7, 0x40),
        ];
        for (byte, bit) in reserved {
            assert!(
                matches!(
                    verify(&quote(&|b| b[attrs + byte] |= bit), true),
                    Err(TdxError::TdAttributes(why)) if why.contains("reserved")
                ),
                "TD_ATTRIBUTES byte {byte} bit {bit:#x}"
            );
        }
        // The debug bit is still its own refusal, and the lab knob lifts only that one.
        assert!(matches!(verify(&quote(&|b| b[attrs] |= 1), false), Err(TdxError::DebugTd)));
        verify(&quote(&|b| b[attrs] |= 1), true).expect("debug TD under the lab knob");

        let foreign: [(&dyn Fn(&mut [u8]), &str); 3] = [
            (&|b: &mut [u8]| b[TDX_BODY_OFF_MRSIGNERSEAM + 47] = 1, "MRSIGNERSEAM"),
            (&|b: &mut [u8]| b[TDX_BODY_OFF_SEAMATTRIBUTES] = 1, "SEAMATTRIBUTES"),
            (
                &|b: &mut [u8]| b[TDX_BODY_OFF_MRSEAM..TDX_BODY_OFF_MRSEAM + MR_LEN].fill(0),
                "MRSEAM",
            ),
        ];
        for (edit, what) in foreign {
            assert!(
                matches!(
                    verify(&quote(edit), false),
                    Err(TdxError::UntrustedSeam(why)) if why.contains(what)
                ),
                "{what}"
            );
        }
    }

    #[test]
    fn each_boot_register_is_in_the_measurement() {
        let boot = [[1u8; MR_LEN], [2; MR_LEN], [3; MR_LEN], [4; MR_LEN]];
        let fold = |r: &[[u8; MR_LEN]; 4]| fold_tdx_measurement(&r[0], &r[1], &r[2], &r[3]);
        for i in 0..4 {
            let mut other = boot;
            other[i][0] ^= 0xFF;
            assert_ne!(fold(&boot), fold(&other), "register {i}");
        }
    }
}
