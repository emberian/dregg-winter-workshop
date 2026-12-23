// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared vendor-neutral types for multi-vendor TEE hardware attestation verification.

use std::collections::BTreeSet;
use std::time::{SystemTime, UNIX_EPOCH};

use dcap_qvl::QuoteCollateralV3;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::nitro::{self, NitroVerifiedReport};
use crate::snp::{self, SnpPolicy, SnpProduct, SnpVerified, TcbVersion};
use crate::tdx::{self, TdxVerifiedReport, DEFAULT_ACCEPTED_STATUS, MR_LEN, NO_SERVICE_TD};

/// Hardware enclave vendor supported by `tee-verify-core`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TeeVendor {
    AmdSevSnp = 1,
    IntelTdx = 2,
    AwsNitro = 3,
}

/// Outcome of the platform TCB / firmware evaluation.
///
/// Unlike a boolean `tcb_ok`, this separates "TCB met the configured policy floor" from "platform
/// exposes no TCB rung" (AWS Nitro) and "collateral was not supplied" (offline TDX chain-only
/// check).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TcbStatus {
    /// Platform TCB / firmware version was evaluated against policy and met the floor.
    MetPolicy,
    /// Platform TCB / firmware version was evaluated and fell below the configured floor.
    BelowPolicy,
    /// Platform attestation format carries no microcode/firmware TCB version (AWS Nitro).
    NoPolicyOnPlatform,
    /// Quote cryptographic chain verified, but vendor DCAP TCB collateral was not supplied.
    CollateralNotProvided,
}

impl TcbStatus {
    /// `true` iff a TCB policy ran and actively rejected the platform as down-level.
    pub fn is_refusal(self) -> bool {
        matches!(self, TcbStatus::BelowPolicy)
    }

    /// `true` iff a TCB policy ran and succeeded.
    pub fn is_met(self) -> bool {
        matches!(self, TcbStatus::MetPolicy)
    }
}

/// Native vendor hardware attestation evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Evidence {
    /// CBOR `COSE_Sign1` (ES384) AWS Nitro Enclaves attestation document.
    Nitro(Vec<u8>),
    /// AMD SEV-SNP 1184-byte `ATTESTATION_REPORT` plus DER chain `VCEK`, `ASK`, `ARK` (leaf first).
    SevSnp {
        report: Vec<u8>,
        vcek: Vec<u8>,
        ask: Vec<u8>,
        ark: Vec<u8>,
    },
    /// Intel TDX DCAP v4 quote (PCK certificate chain embedded as certification data type 5).
    Tdx(Vec<u8>),
}

impl Evidence {
    pub fn vendor(&self) -> TeeVendor {
        match self {
            Evidence::Nitro(_) => TeeVendor::AwsNitro,
            Evidence::SevSnp { .. } => TeeVendor::AmdSevSnp,
            Evidence::Tdx(_) => TeeVendor::IntelTdx,
        }
    }
}

/// Pinned hardware trust anchors, optional CRLs, and optional Intel DCAP collateral.
///
/// Fail-closed: a certificate chain is accepted ONLY if its root certificate is byte-identical to
/// an anchor in the matching vendor slot. Use [`TrustAnchors::production`] for embedded real
/// vendor roots (AWS Nitro Root G1, AMD Milan/Genoa/Turin ARKs, Intel SGX Root CA).
#[derive(Clone, Debug, Default)]
pub struct TrustAnchors {
    /// Pinned AWS Nitro Enclaves Root CA DERs.
    pub aws_nitro: Vec<Vec<u8>>,
    /// Pinned AMD SEV-SNP Root Key (ARK) DERs.
    pub amd_ark: Vec<Vec<u8>>,
    /// Optional DER CRLs issued by AMD ARK or ASK.
    pub amd_crls: Vec<Vec<u8>>,
    /// Pinned Intel SGX/TDX Root CA DERs.
    pub intel_root: Vec<Vec<u8>>,
    /// Optional DER CRLs issued by Intel Root CA or PCK CA (applied during chain verification).
    pub intel_crls: Vec<Vec<u8>>,
    /// Optional Intel DCAP v3 collateral (TCB info, QE identity, PCK/Root CRLs) for full TDX
    /// collateral verification via `dcap-qvl`.
    pub tdx_collateral: Option<QuoteCollateralV3>,
}

impl TrustAnchors {
    /// Embedded real hardware roots: AWS Nitro Root G1, AMD Milan/Genoa/Turin ARKs, and Intel
    /// SGX Root CA.
    pub fn production() -> Self {
        Self {
            aws_nitro: vec![nitro::aws_nitro_root_der()],
            amd_ark: [SnpProduct::Milan, SnpProduct::Genoa, SnpProduct::Turin]
                .into_iter()
                .map(|p| snp::SnpTrust::for_product(p).expect("embedded AMD root").ark_der)
                .collect(),
            amd_crls: Vec::new(),
            intel_root: vec![tdx::intel_sgx_root_ca_der()],
            intel_crls: Vec::new(),
            tdx_collateral: None,
        }
    }

    /// Add one DER root certificate for `vendor`.
    pub fn insert(&mut self, vendor: TeeVendor, der: Vec<u8>) {
        match vendor {
            TeeVendor::AwsNitro => self.aws_nitro.push(der),
            TeeVendor::AmdSevSnp => self.amd_ark.push(der),
            TeeVendor::IntelTdx => self.intel_root.push(der),
        }
    }

    /// Return the pinned root DERs for `vendor`.
    pub fn for_vendor(&self, vendor: TeeVendor) -> &[Vec<u8>] {
        match vendor {
            TeeVendor::AwsNitro => &self.aws_nitro,
            TeeVendor::AmdSevSnp => &self.amd_ark,
            TeeVendor::IntelTdx => &self.intel_root,
        }
    }

    /// Attach an AMD KDS DER CRL (ARK- or ASK-issued) to be enforced on SEV-SNP chains.
    pub fn with_amd_crl(mut self, crl_der: Vec<u8>) -> Self {
        self.amd_crls.push(crl_der);
        self
    }

    /// Attach an Intel DER CRL (Root- or PCK-CA-issued) to be enforced on TDX chains.
    pub fn with_intel_crl(mut self, crl_der: Vec<u8>) -> Self {
        self.intel_crls.push(crl_der);
        self
    }

    /// Attach pre-fetched Intel DCAP v3 collateral for full TDX TCB/FMSPC/CRL verification.
    pub fn with_tdx_collateral(mut self, collateral: QuoteCollateralV3) -> Self {
        self.tdx_collateral = Some(collateral);
        self
    }

    /// Deserialize an Intel PCS/PCCS collateral bundle, including its signed TCB info, signed QE
    /// identity, issuer chains, and root/PCK CRLs. Signatures and freshness are enforced during
    /// quote verification; malformed or incomplete bundles are rejected here.
    pub fn with_tdx_collateral_json(mut self, json: &str) -> Result<Self, String> {
        self.tdx_collateral = Some(tdx::parse_collateral_json(json)?);
        Ok(self)
    }
}

/// Verification timestamp and freshness window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyTime {
    /// Seconds since the Unix epoch used for X.509 validity, CRL currency, and Nitro freshness.
    pub now_unix: i64,
    /// Maximum age (seconds) of a Nitro document relative to `now_unix`. `None` disables the
    /// wall-clock age gate (certificate validity is still checked, at the document's timestamp and at
    /// `now_unix`).
    pub nitro_max_age_secs: Option<u64>,
}

impl VerifyTime {
    /// Verify at `now_unix` with the default 3600s Nitro freshness window.
    pub fn at(now_unix: i64) -> Self {
        Self {
            now_unix,
            nitro_max_age_secs: Some(nitro::DEFAULT_MAX_DOC_AGE_SECS),
        }
    }

    /// Verify at `now_unix` without enforcing Nitro document age (for archived fixtures or when
    /// freshness is enforced via a nonce bound in `report_data`/`nonce`).
    pub fn at_without_nitro_freshness(now_unix: i64) -> Self {
        Self {
            now_unix,
            nitro_max_age_secs: None,
        }
    }

    /// Fail-closed wall-clock time; refuses if the host system clock reads before the Unix epoch.
    pub fn now() -> Result<Self, String> {
        let secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| "system clock is before the Unix epoch; refused".to_string())?
            .as_secs();
        let now_unix = i64::try_from(secs)
            .map_err(|_| "system clock seconds overflow i64; refused".to_string())?;
        Ok(Self::at(now_unix))
    }
}

/// Policy enforced by [`crate::verify_evidence_with_policy`].
///
/// Defaults are strict:
/// - SEV-SNP: refuses DEBUG, MIGRATE_MA, non-VMPL0, reserved-bit violations, and VCEK
///   corroboration mismatches; requires TCB >= `min_tcb`.
/// - Intel TDX: requires DCAP collateral ([`TrustAnchors::tdx_collateral`]) and refuses a quote
///   without it, refuses debug TDs, refuses unpinned TD 1.5 service TDs, accepts only
///   `"UpToDate"` DCAP TCB status. A quote whose TCB nobody evaluated is accepted only under
///   [`VerifyPolicy::chain_only_offline`], and then reports `TcbStatus::CollateralNotProvided`.
/// - Refuses any `TcbStatus::BelowPolicy` verdict.
#[derive(Clone, Debug)]
pub struct VerifyPolicy {
    pub snp: SnpPolicy,
    /// Optional explicit SNP product override. When `None`, the product is identified from the
    /// matched embedded AMD ARK (Milan/Genoa/Turin) or VCEK `fmcSPL` extension.
    pub snp_product: Option<SnpProduct>,
    pub tdx_accepted_statuses: BTreeSet<String>,
    pub tdx_accepted_service_tds: BTreeSet<[u8; MR_LEN]>,
    pub tdx_allow_debug: bool,
    /// When `true` (default), TDX verification refuses unless `TrustAnchors::tdx_collateral` is
    /// provided. `false` is the chain-only mode: the quote's signatures, its PCK chain and the
    /// quoting enclave's identity are checked, and revocation as `require_crl` says; its platform
    /// TCB is not.
    pub require_tdx_collateral: bool,
    /// When `true` (default), SNP requires current ARK- and ASK-issued CRLs covering ASK and VCEK,
    /// and TDX requires current root- and PCK-CA-issued CRLs covering the PCK CA and PCK leaf.
    /// Intel's signed DCAP bundle supplies its pair; AMD CRLs are explicit trust-anchor inputs.
    pub require_crl: bool,
    /// When `true` (default), any `TcbStatus::BelowPolicy` result is turned into
    /// [`VerifyError::TcbBelowPolicy`].
    pub require_tcb_met: bool,
    /// The 64 bytes the caller asked the enclave to bind (its nonce or key digest). When set,
    /// the evidence's `REPORT_DATA` (SNP, TDX) or `user_data` (Nitro) must equal it exactly, and
    /// a Nitro document without `user_data` is refused. SNP and TDX reports carry no timestamp:
    /// this binding is what makes one fresh.
    pub expected_report_data: Option<[u8; 64]>,
}

impl Default for VerifyPolicy {
    fn default() -> Self {
        let mut tdx_accepted_statuses = BTreeSet::new();
        tdx_accepted_statuses.insert(DEFAULT_ACCEPTED_STATUS.to_string());
        let mut tdx_accepted_service_tds = BTreeSet::new();
        tdx_accepted_service_tds.insert(NO_SERVICE_TD);
        Self {
            snp: SnpPolicy::production(),
            snp_product: None,
            tdx_accepted_statuses,
            tdx_accepted_service_tds,
            tdx_allow_debug: false,
            require_tdx_collateral: true,
            require_crl: true,
            require_tcb_met: true,
            expected_report_data: None,
        }
    }
}

impl VerifyPolicy {
    /// Strict production policy requiring Intel DCAP TCB collateral for every TDX quote. This
    /// is the default; the name states the requirement at the call site.
    pub fn strict_with_collateral() -> Self {
        Self::default()
    }

    /// The explicit offline/test policy: drop the TDX collateral requirement, the non-zero SNP TCB
    /// floor, and mandatory CRL coverage. A TDX quote then verifies on its signatures and PCK chain
    /// alone and reports `TcbStatus::CollateralNotProvided`; a zero-TCB synthetic SNP report can be
    /// used only under this visible opt-out or [`VerifyPolicy::with_min_snp_tcb`] with `ZERO`.
    pub fn chain_only_offline() -> Self {
        Self {
            snp: SnpPolicy::new(TcbVersion::ZERO, 0),
            require_tdx_collateral: false,
            require_crl: false,
            ..Self::default()
        }
    }

    /// Override the SNP TCB floor. Passing [`TcbVersion::ZERO`] deliberately disables the floor;
    /// production callers should normally retain the non-zero default instead.
    pub fn with_min_snp_tcb(mut self, min_tcb: TcbVersion) -> Self {
        self.snp.min_tcb = min_tcb;
        self
    }

    /// Explicitly enable or disable mandatory SNP/TDX CRL coverage.
    pub fn with_require_crl(mut self, require: bool) -> Self {
        self.require_crl = require;
        self
    }

    /// Require the evidence to bind exactly these 64 bytes
    /// (see [`VerifyPolicy::expected_report_data`]).
    pub fn with_expected_report_data(mut self, report_data: [u8; 64]) -> Self {
        self.expected_report_data = Some(report_data);
        self
    }

    pub fn with_snp_policy(mut self, snp: SnpPolicy) -> Self {
        self.snp = snp;
        self
    }

    pub fn with_snp_product(mut self, product: SnpProduct) -> Self {
        self.snp_product = Some(product);
        self
    }

    pub fn with_require_tdx_collateral(mut self, require: bool) -> Self {
        self.require_tdx_collateral = require;
        self
    }

    pub fn with_tdx_accepted_statuses<I, S>(mut self, statuses: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.tdx_accepted_statuses = statuses.into_iter().map(Into::into).collect();
        self
    }
}

/// Vendor-specific verified attestation details.
#[derive(Clone, Debug)]
pub enum VerifiedDetails {
    Nitro(Box<NitroVerifiedReport>),
    SevSnp(Box<SnpVerified>),
    Tdx(Box<TdxVerifiedReport>),
}

/// Unified result returned by [`crate::verify_evidence`] / [`crate::verify_evidence_with_policy`].
#[derive(Clone, Debug)]
pub struct VerifiedAttestation {
    pub vendor: TeeVendor,
    /// Primary 48-byte launch measurement:
    /// - AMD SEV-SNP: `MEASUREMENT` (48 bytes)
    /// - Intel TDX: `MRTD` (48 bytes)
    /// - AWS Nitro: `PCR0` (48 bytes)
    pub measurement: [u8; 48],
    /// Folded 32-byte code identity:
    /// - AMD SEV-SNP: `SHA-256(MEASUREMENT)`
    /// - Intel TDX: `SHA-256(MRTD || RTMR0 || RTMR1 || RTMR2)` (RTMR3 excluded)
    /// - AWS Nitro: `SHA-256(PCR0 || PCR1 || PCR2)`
    pub folded_measurement: [u8; 32],
    /// Caller-bound `report_data` (64 bytes for SNP/TDX; `user_data` bytes for Nitro).
    pub report_data: Vec<u8>,
    /// Outcome of the platform TCB evaluation.
    pub tcb: TcbStatus,
    /// Full vendor-specific verified report.
    pub details: VerifiedDetails,
}

/// Structured failure returned by [`crate::verify_evidence`] /
/// [`crate::verify_evidence_with_policy`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum VerifyError {
    #[error("no pinned attestation root for {0:?}")]
    NoPinnedRoot(TeeVendor),
    #[error("chain does not end at a pinned root")]
    UnpinnedRoot,
    #[error("parse error: {0}")]
    Parse(String),
    #[error("certificate chain error: {0}")]
    Chain(String),
    #[error("signature verification failed: {0}")]
    Signature(String),
    #[error("freshness check failed: {0}")]
    Freshness(String),
    #[error("policy check failed: {0}")]
    Policy(String),
    #[error("TCB below configured policy floor: {0}")]
    TcbBelowPolicy(String),
    #[error("revocation check failed: {0}")]
    Revoked(String),
    #[error("missing required CRL covering {cert} for {vendor:?}")]
    MissingCrl {
        vendor: TeeVendor,
        cert: &'static str,
    },
    #[error("missing required DCAP collateral for TDX verification")]
    MissingCollateral,
    #[error("report data check failed: {0}")]
    ReportData(String),
}
