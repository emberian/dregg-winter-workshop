// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Vendor wire evidence and X.509 chain verification for the three enclave vendors.
//!
//! Each verifier takes the vendor's native evidence, walks its certificate chain to a pinned
//! root, checks the evidence signature under the chain's leaf key, and returns the launch
//! measurement and the 64-byte caller-bound `report_data`:
//!
//! - **AWS Nitro**: a CBOR `COSE_Sign1` (`ES384`) attestation document. The leaf `certificate`
//!   chains through `cabundle` to the pinned AWS Nitro root; certificate validity is evaluated at
//!   the document's own timestamp. Measurement is `PCR0` (48 bytes), `report_data` is `user_data`.
//! - **AMD SEV-SNP**: the 1184-byte `ATTESTATION_REPORT` (version 2..=5, `REPORT_DATA` at `0x50`,
//!   `MEASUREMENT` at `0x90`, ECDSA P-384 `r || s` at `0x2A0`) with an `ARK -> ASK -> VCEK` chain
//!   (RSA-PSS-SHA384 links for the real AMD roots).
//! - **Intel TDX v4**: a 48-byte header, a 584-byte TD report (`MRTD` at 136, `REPORTDATA` at 520)
//!   and the ECDSA quote-signature block. The quote signature is by the P-256 attestation key; the
//!   QE report binds that key and is signed by the PCK leaf, which chains to the pinned Intel root.
//!
//! Not evaluated here: TCB level and revocation collateral (AMD CRLs / KDS TCB, Intel TCB info and
//! QE identity). A caller that needs a TCB floor layers it on the returned values.
//!
//! [`synthetic`] builds the same structures under a certificate chain and key you supply, which is
//! how the tests present evidence without an enclave, and how a shard daemon's
//! [`crate::quorum_net::PkiEvidenceSource`] presents it.

use std::collections::BTreeMap;

use serde::Deserialize;
use serde_bytes::ByteBuf;
use sha2::{Digest, Sha256, Sha384};
use x509_parser::prelude::*;

const AWS_NITRO_ROOT_PEM: &str = include_str!("roots/aws_nitro_root_g1.pem");
const INTEL_SGX_ROOT_PEM: &str = include_str!("roots/intel_sgx_root_ca.pem");
const AMD_CHAIN_PEMS: [&str; 3] = [
    include_str!("roots/amd_milan_cert_chain.pem"),
    include_str!("roots/amd_genoa_cert_chain.pem"),
    include_str!("roots/amd_turin_cert_chain.pem"),
];

/// Pinned trust anchors, DER-encoded. A chain is accepted only if its top certificate is
/// byte-identical to one of the anchors for its vendor.
#[derive(Clone, Debug, Default)]
pub struct TrustAnchors {
    pub aws_nitro: Vec<Vec<u8>>,
    pub amd_ark: Vec<Vec<u8>>,
    pub intel_root: Vec<Vec<u8>>,
}

fn pem_certs(pem: &str) -> Vec<Vec<u8>> {
    Pem::iter_from_buffer(pem.as_bytes())
        .map(|p| p.expect("embedded root PEM is well formed").contents)
        .collect()
}

/// The root certificate in a file a user handed over: a PEM bundle's last certificate, or the
/// whole file when it is DER. The result must parse as a certificate.
pub fn root_certificate(file: &[u8]) -> Result<Vec<u8>, String> {
    let der = if file.starts_with(b"-----BEGIN") {
        let mut certs = Pem::iter_from_buffer(file)
            .map(|p| p.map(|p| p.contents).map_err(|e| format!("PEM: {e}")))
            .collect::<Result<Vec<_>, _>>()?;
        certs.pop().ok_or("no certificate in the PEM file")?
    } else {
        file.to_vec()
    };
    parse_cert(&der)?;
    Ok(der)
}

impl TrustAnchors {
    /// The vendor roots embedded in this crate: AWS Nitro root G1, the AMD Milan/Genoa/Turin
    /// ARKs, and the Intel SGX root CA.
    pub fn production() -> Self {
        Self {
            aws_nitro: pem_certs(AWS_NITRO_ROOT_PEM),
            amd_ark: AMD_CHAIN_PEMS.iter().map(|p| pem_certs(p).pop().expect("chain has an ARK")).collect(),
            intel_root: pem_certs(INTEL_SGX_ROOT_PEM),
        }
    }

    /// Add one DER root for `vendor`.
    pub fn insert(&mut self, vendor: TeeVendor, der: Vec<u8>) {
        match vendor {
            TeeVendor::AwsNitro => self.aws_nitro.push(der),
            TeeVendor::AmdSevSnp => self.amd_ark.push(der),
            TeeVendor::IntelTdx => self.intel_root.push(der),
        }
    }

    pub fn for_vendor(&self, vendor: TeeVendor) -> &[Vec<u8>] {
        match vendor {
            TeeVendor::AwsNitro => &self.aws_nitro,
            TeeVendor::AmdSevSnp => &self.amd_ark,
            TeeVendor::IntelTdx => &self.intel_root,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TeeVendor {
    AmdSevSnp = 1,
    IntelTdx = 2,
    AwsNitro = 3,
}

/// Native vendor evidence, as the platform produces it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Evidence {
    /// CBOR `COSE_Sign1` attestation document.
    Nitro(Vec<u8>),
    /// `ATTESTATION_REPORT` plus the DER chain `VCEK`, `ASK`, `ARK` (leaf first).
    SevSnp { report: Vec<u8>, vcek: Vec<u8>, ask: Vec<u8>, ark: Vec<u8> },
    /// TDX v4 quote; the PCK chain rides inside the quote (certification data type 5).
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

/// What a verified piece of evidence asserts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attested {
    pub vendor: TeeVendor,
    /// Nitro `PCR0`, SNP `MEASUREMENT`, or TDX `MRTD`.
    pub measurement: [u8; 48],
    /// SNP `REPORT_DATA`, TDX `REPORTDATA`, or Nitro `user_data` (up to 64 bytes).
    pub report_data: Vec<u8>,
}

/// Verification time and freshness window.
#[derive(Clone, Copy, Debug)]
pub struct VerifyTime {
    /// Seconds since the Unix epoch used for SNP and TDX certificate validity.
    pub now_unix: i64,
    /// Maximum age of a Nitro document relative to `now_unix`.
    pub nitro_max_age_secs: u64,
}

impl VerifyTime {
    pub fn at(now_unix: i64) -> Self {
        Self { now_unix, nitro_max_age_secs: 3600 }
    }
}

/// Nitro documents may sit this far in the future of the verifier's clock.
pub const NITRO_MAX_FUTURE_SKEW_SECS: i64 = 60;

type R<T> = Result<T, String>;

fn parse_cert(der: &[u8]) -> R<X509Certificate<'_>> {
    let (rest, c) = X509Certificate::from_der(der).map_err(|e| format!("certificate parse: {e}"))?;
    if !rest.is_empty() {
        return Err("trailing bytes after certificate".into());
    }
    Ok(c)
}

const RSASSA_PSS_OID: &str = "1.2.840.113549.1.1.10";

fn verify_rsa_pss_sha384(issuer_spki: &[u8], message: &[u8], signature: &[u8]) -> R<()> {
    use rsa::pkcs1::DecodeRsaPublicKey;
    use rsa::pss::{Signature, VerifyingKey};
    use rsa::signature::Verifier;
    let pk = rsa::RsaPublicKey::from_pkcs1_der(issuer_spki).map_err(|e| format!("issuer RSA key: {e}"))?;
    let sig = Signature::try_from(signature).map_err(|e| format!("PSS signature decode: {e}"))?;
    VerifyingKey::<Sha384>::new(pk).verify(message, &sig).map_err(|e| format!("RSA-PSS-SHA384 verify: {e}"))
}

fn verify_link(child: &X509Certificate<'_>, issuer: &X509Certificate<'_>) -> R<()> {
    if child.issuer() != issuer.subject() {
        return Err("issuer name does not match the next certificate's subject".into());
    }
    if child.signature_algorithm.algorithm.to_id_string() == RSASSA_PSS_OID {
        verify_rsa_pss_sha384(
            issuer.public_key().subject_public_key.data.as_ref(),
            child.tbs_certificate.as_ref(),
            child.signature_value.data.as_ref(),
        )
    } else {
        child.verify_signature(Some(issuer.public_key())).map_err(|e| format!("signature: {e:?}"))
    }
}

/// Walk `chain` (leaf first, root last): the root must be byte-identical to a pinned anchor and
/// self-signed, every other certificate must be signed by its successor, every issuer must be a
/// CA, and every certificate must be valid at `at_unix`.
pub fn verify_chain(chain: &[&[u8]], anchors: &[Vec<u8>], at_unix: i64) -> R<()> {
    let root = chain.last().ok_or("empty certificate chain")?;
    if !anchors.iter().any(|a| a.as_slice() == *root) {
        return Err("chain does not end at a pinned root".into());
    }
    let at = ASN1Time::from_timestamp(at_unix).map_err(|e| format!("verification time: {e}"))?;
    let parsed = chain.iter().map(|d| parse_cert(d)).collect::<R<Vec<_>>>()?;
    for (i, c) in parsed.iter().enumerate() {
        if !c.validity().is_valid_at(at) {
            return Err(format!("certificate {i} is not valid at the verification time"));
        }
        let issuer = parsed.get(i + 1).unwrap_or(c);
        if !issuer.is_ca() {
            return Err(format!("issuer of certificate {i} is not a CA"));
        }
        verify_link(c, issuer).map_err(|e| format!("chain link {i}: {e}"))?;
    }
    Ok(())
}

fn p384_key(cert: &X509Certificate<'_>) -> R<p384::ecdsa::VerifyingKey> {
    p384::ecdsa::VerifyingKey::from_sec1_bytes(cert.public_key().subject_public_key.data.as_ref())
        .map_err(|e| format!("P-384 key: {e}"))
}

fn p256_key(cert: &X509Certificate<'_>) -> R<p256::ecdsa::VerifyingKey> {
    p256::ecdsa::VerifyingKey::from_sec1_bytes(cert.public_key().subject_public_key.data.as_ref())
        .map_err(|e| format!("P-256 key: {e}"))
}

// ---------------------------------------------------------------------------------------------
// AWS Nitro
// ---------------------------------------------------------------------------------------------

#[derive(Deserialize)]
struct CoseSign1(ByteBuf, #[allow(dead_code)] ciborium::value::Value, ByteBuf, ByteBuf);

#[derive(Deserialize)]
struct NitroDoc {
    timestamp: u64,
    pcrs: BTreeMap<u8, ByteBuf>,
    certificate: ByteBuf,
    cabundle: Vec<ByteBuf>,
    #[serde(default)]
    user_data: Option<ByteBuf>,
}

/// COSE algorithm label for ES384.
const COSE_ES384: i64 = -35;

/// Verify a Nitro attestation document; returns the claims and the document timestamp (ms).
pub fn verify_nitro(doc_bytes: &[u8], anchors: &[Vec<u8>], t: VerifyTime) -> R<(Attested, u64)> {
    use p384::ecdsa::signature::Verifier;
    let cose: CoseSign1 = ciborium::from_reader(doc_bytes).map_err(|e| format!("COSE_Sign1 parse: {e}"))?;
    let (protected, payload, sig) = (cose.0.into_vec(), cose.2.into_vec(), cose.3.into_vec());
    let hdr: ciborium::value::Value =
        ciborium::from_reader(protected.as_slice()).map_err(|e| format!("COSE protected header: {e}"))?;
    let alg = hdr.as_map().and_then(|m| {
        m.iter().find(|(k, _)| k.as_integer().map(i128::from) == Some(1)).and_then(|(_, v)| v.as_integer())
    });
    if alg.map(i128::from) != Some(COSE_ES384 as i128) {
        return Err("COSE algorithm is not ES384".into());
    }
    let doc: NitroDoc = ciborium::from_reader(payload.as_slice()).map_err(|e| format!("payload parse: {e}"))?;

    let ts_s = (doc.timestamp / 1000) as i64;
    if ts_s - t.now_unix > NITRO_MAX_FUTURE_SKEW_SECS {
        return Err("document timestamp is ahead of the verifier clock".into());
    }
    if t.now_unix - ts_s > t.nitro_max_age_secs as i64 {
        return Err("stale attestation document".into());
    }
    // cabundle is `[root, intermediates..]`; the chain walk wants leaf first.
    let mut chain: Vec<&[u8]> = vec![doc.certificate.as_ref()];
    chain.extend(doc.cabundle.iter().rev().map(|c| c.as_ref()));
    verify_chain(&chain, anchors, ts_s)?;

    let mut signed = Vec::new();
    ciborium::into_writer(
        &ciborium::value::Value::Array(vec![
            "Signature1".into(),
            ciborium::value::Value::Bytes(protected),
            ciborium::value::Value::Bytes(Vec::new()),
            ciborium::value::Value::Bytes(payload),
        ]),
        &mut signed,
    )
    .map_err(|e| format!("Sig_structure encode: {e}"))?;
    let leaf = parse_cert(doc.certificate.as_ref())?;
    let sig = p384::ecdsa::Signature::from_slice(&sig).map_err(|e| format!("ES384 signature: {e}"))?;
    p384_key(&leaf)?.verify(&signed, &sig).map_err(|e| format!("COSE signature: {e}"))?;

    let pcr0: [u8; 48] = doc
        .pcrs
        .get(&0)
        .ok_or("missing PCR0")?
        .as_ref()
        .try_into()
        .map_err(|_| "PCR0 is not 48 bytes".to_string())?;
    let user_data = doc.user_data.map(|u| u.into_vec()).unwrap_or_default();
    if user_data.len() > 64 {
        return Err("user_data longer than 64 bytes".into());
    }
    Ok((Attested { vendor: TeeVendor::AwsNitro, measurement: pcr0, report_data: user_data }, doc.timestamp))
}

// ---------------------------------------------------------------------------------------------
// AMD SEV-SNP
// ---------------------------------------------------------------------------------------------

pub const SNP_REPORT_LEN: usize = 1184;
const SNP_OFF_REPORT_DATA: usize = 0x50;
const SNP_OFF_MEASUREMENT: usize = 0x90;
const SNP_OFF_SIGNATURE: usize = 0x2A0;
const SNP_COMPONENT_LEN: usize = 72;
const SNP_POLICY_DEBUG: u64 = 1 << 19;

fn rd_u32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("4 bytes"))
}

/// Verify an SEV-SNP report against an `ARK -> ASK -> VCEK` chain.
pub fn verify_snp(
    report: &[u8],
    vcek: &[u8],
    ask: &[u8],
    ark: &[u8],
    anchors: &[Vec<u8>],
    t: VerifyTime,
) -> R<Attested> {
    use p384::ecdsa::signature::Verifier;
    if report.len() != SNP_REPORT_LEN {
        return Err(format!("report is {} bytes, expected {SNP_REPORT_LEN}", report.len()));
    }
    let version = rd_u32(report, 0);
    if !(2..=5).contains(&version) {
        return Err(format!("unsupported report version {version}"));
    }
    if rd_u32(report, 0x34) != 1 {
        return Err("signature algorithm is not ECDSA P-384 / SHA-384".into());
    }
    if (rd_u32(report, 0x48) >> 2) & 0b111 != 0 {
        return Err("report is not signed by a VCEK".into());
    }
    let policy = u64::from_le_bytes(report[0x08..0x10].try_into().expect("8 bytes"));
    if policy & SNP_POLICY_DEBUG != 0 {
        return Err("guest policy permits debugging".into());
    }
    verify_chain(&[vcek, ask, ark], anchors, t.now_unix)?;

    let r = &report[SNP_OFF_SIGNATURE..SNP_OFF_SIGNATURE + SNP_COMPONENT_LEN];
    let s = &report[SNP_OFF_SIGNATURE + SNP_COMPONENT_LEN..SNP_OFF_SIGNATURE + 2 * SNP_COMPONENT_LEN];
    if r[48..].iter().chain(&s[48..]).any(|&b| b != 0) {
        return Err("signature component wider than a P-384 scalar".into());
    }
    let mut rs = [0u8; 96];
    for i in 0..48 {
        rs[i] = r[47 - i];
        rs[48 + i] = s[47 - i];
    }
    let sig = p384::ecdsa::Signature::from_slice(&rs).map_err(|e| format!("signature decode: {e}"))?;
    p384_key(&parse_cert(vcek)?)?
        .verify(&report[..SNP_OFF_SIGNATURE], &sig)
        .map_err(|e| format!("report signature: {e}"))?;

    Ok(Attested {
        vendor: TeeVendor::AmdSevSnp,
        measurement: report[SNP_OFF_MEASUREMENT..SNP_OFF_MEASUREMENT + 48].try_into().expect("48 bytes"),
        report_data: report[SNP_OFF_REPORT_DATA..SNP_OFF_REPORT_DATA + 64].to_vec(),
    })
}

// ---------------------------------------------------------------------------------------------
// Intel TDX v4
// ---------------------------------------------------------------------------------------------

const TDX_HEADER_LEN: usize = 48;
const TDX_BODY_LEN: usize = 584;
const TDX_SIGNED_LEN: usize = TDX_HEADER_LEN + TDX_BODY_LEN;
const TDX_TEE_TYPE: u32 = 0x81;
const TDX_BODY_OFF_TD_ATTRIBUTES: usize = 120;
const TDX_BODY_OFF_MRTD: usize = 136;
const TDX_BODY_OFF_REPORTDATA: usize = 520;
const QE_REPORT_LEN: usize = 384;
const QE_REPORT_OFF_REPORTDATA: usize = 320;
const CERT_TYPE_QE_REPORT: u16 = 6;
const CERT_TYPE_PCK_CHAIN: u16 = 5;

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> R<&'a [u8]> {
        if self.0.len() < n {
            return Err("quote truncated".into());
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u16(&mut self) -> R<u16> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().expect("2 bytes")))
    }
    fn u32(&mut self) -> R<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("4 bytes")))
    }
}

/// Verify a TDX v4 quote: PCK chain to the pinned Intel root, QE report signed by the PCK leaf,
/// attestation key bound into the QE report, TD report signed by the attestation key.
pub fn verify_tdx(quote: &[u8], anchors: &[Vec<u8>], t: VerifyTime) -> R<Attested> {
    use p256::ecdsa::signature::Verifier;
    if quote.len() < TDX_SIGNED_LEN + 4 {
        return Err("quote truncated".into());
    }
    if u16::from_le_bytes([quote[0], quote[1]]) != 4 {
        return Err("quote version is not 4".into());
    }
    if u16::from_le_bytes([quote[2], quote[3]]) != 2 {
        return Err("attestation key type is not ECDSA P-256".into());
    }
    if rd_u32(quote, 4) != TDX_TEE_TYPE {
        return Err("not a TDX quote".into());
    }
    let body = &quote[TDX_HEADER_LEN..TDX_SIGNED_LEN];
    if body[TDX_BODY_OFF_TD_ATTRIBUTES] & 1 != 0 {
        return Err("TD attributes permit debugging".into());
    }
    let mut c = Cursor(&quote[TDX_SIGNED_LEN..]);
    let sig_len = c.u32()? as usize;
    let mut c = Cursor(c.take(sig_len)?);
    let quote_sig = c.take(64)?;
    let ak = c.take(64)?;
    if c.u16()? != CERT_TYPE_QE_REPORT {
        return Err("certification data is not a QE report".into());
    }
    let qe_len = c.u32()? as usize;
    let mut q = Cursor(c.take(qe_len)?);
    let qe_report = q.take(QE_REPORT_LEN)?;
    let qe_sig = q.take(64)?;
    let auth_len = q.u16()? as usize;
    let auth = q.take(auth_len)?;
    if q.u16()? != CERT_TYPE_PCK_CHAIN {
        return Err("PCK certificate chain is missing".into());
    }
    let chain_len = q.u32()? as usize;
    let chain_pem = q.take(chain_len)?;

    let chain_der: Vec<Vec<u8>> = Pem::iter_from_buffer(chain_pem)
        .map(|p| p.map(|p| p.contents).map_err(|e| format!("PCK chain PEM: {e}")))
        .collect::<R<_>>()?;
    let chain: Vec<&[u8]> = chain_der.iter().map(|d| d.as_slice()).collect();
    verify_chain(&chain, anchors, t.now_unix)?;
    let pck = parse_cert(chain[0])?;

    let qe_sig = p256::ecdsa::Signature::from_slice(qe_sig).map_err(|e| format!("QE signature: {e}"))?;
    p256_key(&pck)?.verify(qe_report, &qe_sig).map_err(|e| format!("QE report signature: {e}"))?;

    let mut h = Sha256::new();
    h.update(ak);
    h.update(auth);
    let bound = &qe_report[QE_REPORT_OFF_REPORTDATA..QE_REPORT_OFF_REPORTDATA + 32];
    if h.finalize().as_slice() != bound {
        return Err("attestation key is not bound by the QE report".into());
    }
    let mut sec1 = [0u8; 65];
    sec1[0] = 4;
    sec1[1..].copy_from_slice(ak);
    let ak_key = p256::ecdsa::VerifyingKey::from_sec1_bytes(&sec1).map_err(|e| format!("attestation key: {e}"))?;
    let quote_sig = p256::ecdsa::Signature::from_slice(quote_sig).map_err(|e| format!("quote signature: {e}"))?;
    ak_key.verify(&quote[..TDX_SIGNED_LEN], &quote_sig).map_err(|e| format!("quote signature: {e}"))?;

    Ok(Attested {
        vendor: TeeVendor::IntelTdx,
        measurement: body[TDX_BODY_OFF_MRTD..TDX_BODY_OFF_MRTD + 48].try_into().expect("48 bytes"),
        report_data: body[TDX_BODY_OFF_REPORTDATA..TDX_BODY_OFF_REPORTDATA + 64].to_vec(),
    })
}

/// Verify any vendor's evidence against the pinned anchors.
pub fn verify_evidence(e: &Evidence, anchors: &TrustAnchors, t: VerifyTime) -> R<Attested> {
    let roots = anchors.for_vendor(e.vendor());
    match e {
        Evidence::Nitro(doc) => verify_nitro(doc, roots, t).map(|(a, _)| a),
        Evidence::SevSnp { report, vcek, ask, ark } => verify_snp(report, vcek, ask, ark, roots, t),
        Evidence::Tdx(q) => verify_tdx(q, roots, t),
    }
}

/// Synthetic vendor PKIs and the matching evidence builders.
///
/// A [`Pki`] is a `root -> int -> leaf` certificate chain with the leaf's PKCS#8 key. The builders
/// sign the vendor's native structure with that leaf over a measurement and report data the caller
/// chooses, so the verifiers above accept the result against the chain's root exactly as they
/// accept an enclave's. Nothing here talks to hardware: trust in the evidence is trust in whoever
/// holds `leaf_key`. Tests pin these roots; production pins the vendor roots embedded above.
pub mod synthetic {
    use super::*;
    use p256::pkcs8::DecodePrivateKey as _;
    use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, SignatureAlgorithm};
    use std::io::Write as _;
    use std::path::Path;

    /// A `root -> int -> leaf` chain, DER certificates, plus the leaf's PKCS#8 private key.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Pki {
        pub root: Vec<u8>,
        pub int: Vec<u8>,
        pub leaf: Vec<u8>,
        pub leaf_key: Vec<u8>,
    }

    /// The files of a [`Pki`] directory, as `shard-serve --evidence-pki` reads it.
    pub const PKI_ROOT: &str = "root.der";
    pub const PKI_INT: &str = "int.der";
    pub const PKI_LEAF: &str = "leaf.der";
    pub const PKI_LEAF_KEY: &str = "leaf_key.pkcs8";

    impl Pki {
        /// Write the chain to `dir` as the four PKI files.
        pub fn write_dir(&self, dir: &Path) -> std::io::Result<()> {
            std::fs::create_dir_all(dir)?;
            for (name, der) in [(PKI_ROOT, &self.root), (PKI_INT, &self.int), (PKI_LEAF, &self.leaf), (PKI_LEAF_KEY, &self.leaf_key)] {
                std::fs::File::create(dir.join(name))?.write_all(der)?;
            }
            Ok(())
        }

        /// Read a chain written by [`Pki::write_dir`]. Every certificate must parse.
        pub fn read_dir(dir: &Path) -> Result<Self, String> {
            let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| format!("{}: {e}", dir.join(name).display()));
            let pki = Self { root: read(PKI_ROOT)?, int: read(PKI_INT)?, leaf: read(PKI_LEAF)?, leaf_key: read(PKI_LEAF_KEY)? };
            for (name, der) in [(PKI_ROOT, &pki.root), (PKI_INT, &pki.int), (PKI_LEAF, &pki.leaf)] {
                parse_cert(der).map_err(|e| format!("{name}: {e}"))?;
            }
            Ok(pki)
        }

        /// SHA-256 of the root certificate: a short handle for a banner or a log line.
        pub fn root_digest(&self) -> [u8; 32] {
            Sha256::digest(&self.root).into()
        }
    }

    fn ca_params(cn: &str) -> CertificateParams {
        let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
        p.distinguished_name.push(DnType::CommonName, cn);
        p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        p
    }

    /// `root -> int -> leaf`, all with the same key algorithm. `leaf_expired` ends the leaf's
    /// validity before the unit tests' `NOW`.
    pub fn pki(alg: &'static SignatureAlgorithm, tag: &str, leaf_expired: bool) -> Pki {
        let (rk, ik, lk) = (
            KeyPair::generate_for(alg).unwrap(),
            KeyPair::generate_for(alg).unwrap(),
            KeyPair::generate_for(alg).unwrap(),
        );
        let rp = ca_params(&format!("{tag} root"));
        let root = rp.self_signed(&rk).unwrap();
        let ip = ca_params(&format!("{tag} int"));
        let int = ip.signed_by(&ik, &Issuer::from_params(&rp, &rk)).unwrap();
        let mut lp = CertificateParams::new(Vec::<String>::new()).unwrap();
        lp.distinguished_name.push(DnType::CommonName, format!("{tag} leaf"));
        if leaf_expired {
            lp.not_after = rcgen::date_time_ymd(2000, 1, 1);
        }
        let leaf = lp.signed_by(&lk, &Issuer::from_params(&ip, &ik)).unwrap();
        Pki {
            root: root.der().to_vec(),
            int: int.der().to_vec(),
            leaf: leaf.der().to_vec(),
            leaf_key: lk.serialized_der().to_vec(),
        }
    }

    /// A fresh chain for `vendor` with the key algorithm its evidence format signs with: P-384
    /// for Nitro and SEV-SNP, P-256 for TDX.
    pub fn vendor_pki(vendor: TeeVendor, tag: &str) -> Pki {
        match vendor {
            TeeVendor::AwsNitro | TeeVendor::AmdSevSnp => pki(&rcgen::PKCS_ECDSA_P384_SHA384, tag, false),
            TeeVendor::IntelTdx => pki(&rcgen::PKCS_ECDSA_P256_SHA256, tag, false),
        }
    }

    fn p384_signer(k: &[u8]) -> p384::ecdsa::SigningKey {
        p384::ecdsa::SigningKey::from_pkcs8_der(k).unwrap()
    }

    /// `leaf_key` must be a P-384 key for Nitro and SEV-SNP and a P-256 key for TDX.
    pub fn check_key(vendor: TeeVendor, leaf_key: &[u8]) -> Result<(), String> {
        match vendor {
            TeeVendor::AwsNitro | TeeVendor::AmdSevSnp => p384::ecdsa::SigningKey::from_pkcs8_der(leaf_key)
                .map(|_| ())
                .map_err(|e| format!("leaf key is not a P-384 PKCS#8 key: {e}")),
            TeeVendor::IntelTdx => p256::ecdsa::SigningKey::from_pkcs8_der(leaf_key)
                .map(|_| ())
                .map_err(|e| format!("leaf key is not a P-256 PKCS#8 key: {e}")),
        }
    }

    /// `vendor`'s native structure over `measurement` and `report_data`, signed by `pki`'s leaf and
    /// dated `now_unix`: what a platform's attestation call returns to an enclave.
    pub fn evidence(
        vendor: TeeVendor,
        pki: &Pki,
        measurement: [u8; 48],
        report_data: [u8; 64],
        now_unix: i64,
    ) -> Result<Evidence, String> {
        check_key(vendor, &pki.leaf_key)?;
        Ok(match vendor {
            TeeVendor::AwsNitro => {
                Evidence::Nitro(nitro_doc(pki, measurement, &report_data, now_unix as u64 * 1000, &[&pki.root, &pki.int]))
            }
            TeeVendor::AmdSevSnp => Evidence::SevSnp {
                report: snp_report(pki, measurement, report_data, 5),
                vcek: pki.leaf.clone(),
                ask: pki.int.clone(),
                ark: pki.root.clone(),
            },
            TeeVendor::IntelTdx => Evidence::Tdx(tdx_quote(pki, measurement, report_data)),
        })
    }

    pub fn nitro_doc(p: &Pki, pcr0: [u8; 48], user_data: &[u8], ts_ms: u64, cabundle: &[&[u8]]) -> Vec<u8> {
        use ciborium::value::Value as V;
        use p384::ecdsa::signature::Signer;
        let bytes = |b: &[u8]| V::Bytes(b.to_vec());
        let payload_v = V::Map(vec![
            (V::Text("module_id".into()), V::Text("i-test".into())),
            (V::Text("digest".into()), V::Text("SHA384".into())),
            (V::Text("timestamp".into()), V::Integer(ts_ms.into())),
            (V::Text("pcrs".into()), V::Map((0u8..3).map(|i| (V::Integer(i.into()), bytes(&if i == 0 { pcr0 } else { [i; 48] }))).collect())),
            (V::Text("certificate".into()), bytes(&p.leaf)),
            (V::Text("cabundle".into()), V::Array(cabundle.iter().map(|c| bytes(c)).collect())),
            (V::Text("user_data".into()), bytes(user_data)),
        ]);
        let mut payload = Vec::new();
        ciborium::into_writer(&payload_v, &mut payload).unwrap();
        let mut protected = Vec::new();
        ciborium::into_writer(&V::Map(vec![(V::Integer(1.into()), V::Integer((-35i64).into()))]), &mut protected).unwrap();
        let mut signed = Vec::new();
        ciborium::into_writer(
            &V::Array(vec![V::Text("Signature1".into()), bytes(&protected), bytes(&[]), bytes(&payload)]),
            &mut signed,
        )
        .unwrap();
        let sig: p384::ecdsa::Signature = p384_signer(&p.leaf_key).sign(&signed);
        let mut out = Vec::new();
        ciborium::into_writer(&V::Array(vec![bytes(&protected), V::Map(vec![]), bytes(&payload), bytes(&sig.to_bytes())]), &mut out).unwrap();
        out
    }

    pub fn snp_report(p: &Pki, measurement: [u8; 48], report_data: [u8; 64], version: u32) -> Vec<u8> {
        use p384::ecdsa::signature::Signer;
        let mut r = vec![0u8; SNP_REPORT_LEN];
        r[0..4].copy_from_slice(&version.to_le_bytes());
        r[0x08..0x10].copy_from_slice(&(1u64 << 17).to_le_bytes());
        r[0x34..0x38].copy_from_slice(&1u32.to_le_bytes());
        r[SNP_OFF_REPORT_DATA..SNP_OFF_REPORT_DATA + 64].copy_from_slice(&report_data);
        r[SNP_OFF_MEASUREMENT..SNP_OFF_MEASUREMENT + 48].copy_from_slice(&measurement);
        let sig: p384::ecdsa::Signature = p384_signer(&p.leaf_key).sign(&r[..SNP_OFF_SIGNATURE]);
        let sb = sig.to_bytes();
        for i in 0..48 {
            r[SNP_OFF_SIGNATURE + i] = sb[47 - i];
            r[SNP_OFF_SIGNATURE + SNP_COMPONENT_LEN + i] = sb[95 - i];
        }
        r
    }

    pub fn tdx_quote(pck: &Pki, mrtd: [u8; 48], report_data: [u8; 64]) -> Vec<u8> {
        use p256::ecdsa::signature::Signer;
        let mut q = vec![0u8; TDX_SIGNED_LEN];
        q[0..2].copy_from_slice(&4u16.to_le_bytes());
        q[2..4].copy_from_slice(&2u16.to_le_bytes());
        q[4..8].copy_from_slice(&TDX_TEE_TYPE.to_le_bytes());
        let b = TDX_HEADER_LEN;
        q[b + TDX_BODY_OFF_MRTD..b + TDX_BODY_OFF_MRTD + 48].copy_from_slice(&mrtd);
        q[b + TDX_BODY_OFF_REPORTDATA..b + TDX_BODY_OFF_REPORTDATA + 64].copy_from_slice(&report_data);
        let ak = p256::ecdsa::SigningKey::from_bytes(&[7u8; 32].into()).unwrap();
        let ak_pub = ak.verifying_key().to_encoded_point(false);
        let ak_xy = &ak_pub.as_bytes()[1..];
        let auth = b"qe-auth".to_vec();
        let mut qe = vec![0u8; QE_REPORT_LEN];
        let mut h = Sha256::new();
        h.update(ak_xy);
        h.update(&auth);
        qe[QE_REPORT_OFF_REPORTDATA..QE_REPORT_OFF_REPORTDATA + 32].copy_from_slice(&h.finalize());
        let pck_key = p256::ecdsa::SigningKey::from_pkcs8_der(&pck.leaf_key).unwrap();
        let qe_sig: p256::ecdsa::Signature = pck_key.sign(&qe);
        let quote_sig: p256::ecdsa::Signature = ak.sign(&q);
        let pem = |der: &[u8]| ::pem::encode(&::pem::Pem::new("CERTIFICATE", der.to_vec()));
        let chain = format!("{}{}{}", pem(&pck.leaf), pem(&pck.int), pem(&pck.root));
        let mut cert = Vec::new();
        cert.extend_from_slice(&qe);
        cert.extend_from_slice(&qe_sig.to_bytes());
        cert.extend_from_slice(&(auth.len() as u16).to_le_bytes());
        cert.extend_from_slice(&auth);
        cert.extend_from_slice(&CERT_TYPE_PCK_CHAIN.to_le_bytes());
        cert.extend_from_slice(&(chain.len() as u32).to_le_bytes());
        cert.extend_from_slice(chain.as_bytes());
        let mut sd = Vec::new();
        sd.extend_from_slice(&quote_sig.to_bytes());
        sd.extend_from_slice(ak_xy);
        sd.extend_from_slice(&CERT_TYPE_QE_REPORT.to_le_bytes());
        sd.extend_from_slice(&(cert.len() as u32).to_le_bytes());
        sd.extend_from_slice(&cert);
        q.extend_from_slice(&(sd.len() as u32).to_le_bytes());
        q.extend_from_slice(&sd);
        q
    }

    /// One synthetic PKI per vendor plus the pinned binary and session nonce, for the unit tests.
    #[cfg(test)]
    pub(crate) mod rig {
        use super::*;
        use crate::enclave_quorum::{sha384, shard_report_data, QuorumPolicy, ShardQuote};
        use std::collections::BTreeSet;

        pub const NOW: i64 = 1_800_000_000;

        pub struct Rig {
            pub nitro: Pki,
            pub snp: Pki,
            pub tdx: Pki,
            pub binary: [u8; 48],
            pub nonce: [u8; 32],
        }

        impl Rig {
            pub fn new() -> Self {
                Self {
                    nitro: pki(&rcgen::PKCS_ECDSA_P384_SHA384, "nitro", false),
                    snp: pki(&rcgen::PKCS_ECDSA_P384_SHA384, "snp", false),
                    tdx: pki(&rcgen::PKCS_ECDSA_P256_SHA256, "tdx", false),
                    binary: sha384(b"dreggference-shard v1"),
                    nonce: [0x5E; 32],
                }
            }

            pub fn pki(&self, v: TeeVendor) -> &Pki {
                match v {
                    TeeVendor::AwsNitro => &self.nitro,
                    TeeVendor::AmdSevSnp => &self.snp,
                    TeeVendor::IntelTdx => &self.tdx,
                }
            }

            pub fn anchors(&self) -> TrustAnchors {
                TrustAnchors {
                    aws_nitro: vec![self.nitro.root.clone()],
                    amd_ark: vec![self.snp.root.clone()],
                    intel_root: vec![self.tdx.root.clone()],
                }
            }

            pub fn policy(&self, min: usize) -> QuorumPolicy {
                QuorumPolicy {
                    anchors: self.anchors(),
                    allowed_binaries: BTreeSet::from([self.binary]),
                    min_distinct_vendors: min,
                    session_nonce: self.nonce,
                    time: VerifyTime::at(NOW),
                }
            }

            pub fn nitro_evidence(&self, m: [u8; 48], rd: &[u8]) -> Evidence {
                Evidence::Nitro(nitro_doc(&self.nitro, m, rd, NOW as u64 * 1000, &[&self.nitro.root, &self.nitro.int]))
            }

            pub fn snp_evidence(&self, m: [u8; 48], rd: [u8; 64]) -> Evidence {
                Evidence::SevSnp {
                    report: snp_report(&self.snp, m, rd, 5),
                    vcek: self.snp.leaf.clone(),
                    ask: self.snp.int.clone(),
                    ark: self.snp.root.clone(),
                }
            }

            pub fn tdx_evidence(&self, m: [u8; 48], rd: [u8; 64]) -> Evidence {
                Evidence::Tdx(tdx_quote(&self.tdx, m, rd))
            }

            pub fn evidence(&self, v: TeeVendor, m: [u8; 48], rd: [u8; 64]) -> Evidence {
                match v {
                    TeeVendor::AwsNitro => self.nitro_evidence(m, &rd),
                    TeeVendor::AmdSevSnp => self.snp_evidence(m, rd),
                    TeeVendor::IntelTdx => self.tdx_evidence(m, rd),
                }
            }

            /// A well-formed quote for `vendor` with shard key `[key; 32]`.
            pub fn quote(&self, v: TeeVendor, m: [u8; 48], key: u8) -> ShardQuote {
                let pk = [key; 32];
                ShardQuote { ephemeral_shard_pubkey: pk, evidence: self.evidence(v, m, shard_report_data(&self.nonce, &pk)) }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::synthetic::rig::*;
    use super::synthetic::*;
    use super::*;

    const REAL_NITRO: &[u8] = include_bytes!("../tests/data/nitro_attestation_doc.bin");
    const REAL_TDX: &[u8] = include_bytes!("../tests/data/tdx_v4_quote.bin");

    fn t() -> VerifyTime {
        VerifyTime::at(NOW)
    }

    #[test]
    fn real_nitro_document_verifies_against_the_embedded_aws_root() {
        let anchors = TrustAnchors::production();
        let cose: CoseSign1 = ciborium::from_reader(REAL_NITRO).unwrap();
        let doc: NitroDoc = ciborium::from_reader(cose.2.as_ref()).unwrap();
        let at = VerifyTime::at((doc.timestamp / 1000) as i64 + 10);
        let (a, _ts) = verify_nitro(REAL_NITRO, &anchors.aws_nitro, at).unwrap();
        assert_eq!(a.report_data, vec![0xAB; 32]);
        assert_eq!(a.vendor, TeeVendor::AwsNitro);
        let rig = Rig::new();
        assert!(verify_nitro(REAL_NITRO, &rig.anchors().aws_nitro, at).is_err());
        let mut bad = REAL_NITRO.to_vec();
        let mid = bad.len() / 2;
        bad[mid] ^= 0xFF;
        assert!(verify_nitro(&bad, &anchors.aws_nitro, at).is_err());
        assert!(verify_nitro(REAL_NITRO, &anchors.aws_nitro, t()).is_err(), "document is stale at NOW");
    }

    #[test]
    fn real_tdx_quote_chains_to_the_embedded_intel_root_and_verifies_both_signatures() {
        let anchors = TrustAnchors::production();
        let at = VerifyTime::at(1_780_000_000);
        let a = verify_tdx(REAL_TDX, &anchors.intel_root, at).unwrap();
        assert_eq!(a.vendor, TeeVendor::IntelTdx);
        assert_ne!(a.measurement, [0u8; 48]);
        let rig = Rig::new();
        assert!(verify_tdx(REAL_TDX, &rig.anchors().intel_root, at).is_err());
        let mut bad = REAL_TDX.to_vec();
        bad[TDX_HEADER_LEN + TDX_BODY_OFF_MRTD] ^= 1;
        let e = verify_tdx(&bad, &anchors.intel_root, at).unwrap_err();
        assert!(e.contains("quote signature"), "{e}");
    }

    #[test]
    fn real_amd_ark_signs_the_ask_with_rsa_pss() {
        for pem in AMD_CHAIN_PEMS {
            let certs = pem_certs(pem);
            assert_eq!(certs.len(), 2);
            let (ask, ark) = (&certs[0], &certs[1]);
            verify_chain(&[ask, ark], std::slice::from_ref(ark), t().now_unix).unwrap();
            assert!(verify_chain(&[ark, ask], std::slice::from_ref(ask), t().now_unix).is_err());
            let other = TrustAnchors::production().aws_nitro;
            assert!(verify_chain(&[ask, ark], &other, t().now_unix).is_err());
        }
    }

    #[test]
    fn synthetic_nitro_chain_walk() {
        let rig = Rig::new();
        let doc = rig.nitro_evidence(rig.binary, &[1; 64]);
        let a = verify_evidence(&doc, &rig.anchors(), t()).unwrap();
        assert_eq!((a.measurement, a.report_data), (rig.binary, vec![1; 64]));
        let other = Rig::new();
        assert!(verify_evidence(&doc, &other.anchors(), t()).is_err());
        let gap = nitro_doc(&rig.nitro, rig.binary, &[1; 64], NOW as u64 * 1000, &[&rig.nitro.root]);
        assert!(verify_nitro(&gap, &rig.anchors().aws_nitro, t()).is_err());
        let expired = pki(&rcgen::PKCS_ECDSA_P384_SHA384, "nitro", true);
        let d = nitro_doc(&expired, rig.binary, &[1; 64], NOW as u64 * 1000, &[&expired.root, &expired.int]);
        assert!(verify_nitro(&d, &[expired.root.clone()], t()).unwrap_err().contains("not valid"));
        let cab = [rig.nitro.root.as_slice(), rig.nitro.int.as_slice()];
        let old = nitro_doc(&rig.nitro, rig.binary, &[1; 64], (NOW as u64 - 7200) * 1000, &cab);
        assert!(verify_nitro(&old, &rig.anchors().aws_nitro, t()).unwrap_err().contains("stale"));
        let future = nitro_doc(&rig.nitro, rig.binary, &[1; 64], (NOW as u64 + 600) * 1000, &cab);
        assert!(verify_nitro(&future, &rig.anchors().aws_nitro, t()).unwrap_err().contains("ahead"));
        let mut forged = nitro_doc(&rig.nitro, rig.binary, &[1; 64], NOW as u64 * 1000, &cab);
        let n = forged.len();
        forged[n - 1] ^= 1;
        assert!(verify_nitro(&forged, &rig.anchors().aws_nitro, t()).unwrap_err().contains("COSE signature"));
    }

    #[test]
    fn synthetic_snp_report_and_chain() {
        let rig = Rig::new();
        let ev = rig.snp_evidence(rig.binary, [9; 64]);
        let a = verify_evidence(&ev, &rig.anchors(), t()).unwrap();
        assert_eq!((a.measurement, a.report_data), (rig.binary, vec![9; 64]));
        let Evidence::SevSnp { report, vcek, ask, ark } = ev else { unreachable!() };
        let anchors = rig.anchors().amd_ark;
        for off in [SNP_OFF_MEASUREMENT, SNP_OFF_REPORT_DATA] {
            let mut r = report.clone();
            r[off] ^= 1;
            assert!(verify_snp(&r, &vcek, &ask, &ark, &anchors, t()).unwrap_err().contains("report signature"));
        }
        for v in [1u32, 6] {
            let r = snp_report(&rig.snp, rig.binary, [9; 64], v);
            assert!(verify_snp(&r, &vcek, &ask, &ark, &anchors, t()).unwrap_err().contains("version"));
        }
        for v in 2u32..=5 {
            let r = snp_report(&rig.snp, rig.binary, [9; 64], v);
            verify_snp(&r, &vcek, &ask, &ark, &anchors, t()).unwrap();
        }
        assert!(verify_snp(&report[..1000], &vcek, &ask, &ark, &anchors, t()).is_err());
        assert!(verify_snp(&report, &vcek, &ark, &ask, &anchors, t()).is_err());
        let foreign = Rig::new();
        assert!(verify_snp(&report, &foreign.snp.leaf, &ask, &ark, &anchors, t()).is_err());
        let expired = pki(&rcgen::PKCS_ECDSA_P384_SHA384, "snp", true);
        let r = snp_report(&expired, rig.binary, [9; 64], 5);
        let a2 = [expired.root.clone()];
        assert!(verify_snp(&r, &expired.leaf, &expired.int, &expired.root, &a2, t()).unwrap_err().contains("not valid"));
        let mut dbg = report.clone();
        dbg[0x08..0x10].copy_from_slice(&((1u64 << 17) | (1 << 19)).to_le_bytes());
        assert!(verify_snp(&dbg, &vcek, &ask, &ark, &anchors, t()).is_err());
    }

    #[test]
    fn synthetic_tdx_quote_chain_qe_report_and_attestation_key() {
        let rig = Rig::new();
        let q = tdx_quote(&rig.tdx, rig.binary, [3; 64]);
        let anchors = rig.anchors().intel_root;
        let a = verify_tdx(&q, &anchors, t()).unwrap();
        assert_eq!((a.measurement, a.report_data), (rig.binary, vec![3; 64]));
        for off in [TDX_BODY_OFF_MRTD, TDX_BODY_OFF_REPORTDATA] {
            let mut b = q.clone();
            b[TDX_HEADER_LEN + off] ^= 1;
            assert!(verify_tdx(&b, &anchors, t()).unwrap_err().contains("quote signature"));
        }
        let mut b = q.clone();
        b[TDX_SIGNED_LEN + 4 + 64] ^= 1;
        assert!(verify_tdx(&b, &anchors, t()).is_err());
        assert!(verify_tdx(&q, &Rig::new().anchors().intel_root, t()).is_err());
        assert!(verify_tdx(&q[..TDX_SIGNED_LEN + 8], &anchors, t()).is_err());
        let mut v3 = q.clone();
        v3[0] = 3;
        assert!(verify_tdx(&v3, &anchors, t()).unwrap_err().contains("version"));
        let expired = pki(&rcgen::PKCS_ECDSA_P256_SHA256, "tdx", true);
        let e = tdx_quote(&expired, rig.binary, [3; 64]);
        assert!(verify_tdx(&e, &[expired.root.clone()], t()).unwrap_err().contains("not valid"));
    }
}
