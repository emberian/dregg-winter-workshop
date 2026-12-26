// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure-Rust X.509 certificate-chain and CRL verification primitives.
//!
//! Dispatches signature verification explicitly by OID (fail-closed on any unsupported
//! algorithm): AMD SEV-SNP (RSASSA-PSS-SHA384), AWS Nitro Enclaves (ECDSA-P384-SHA384), Intel TDX
//! DCAP (ECDSA-P256-SHA256), RSA PKCS#1 v1.5 and Ed25519.

use sha2::{Sha256, Sha384, Sha512};
use thiserror::Error;
use x509_parser::prelude::*;

/// `id-RSASSA-PSS` (`1.2.840.113549.1.1.10`) — AMD ARK/ASK/VCEK/CRL signing algorithm
/// (RSA-4096, MGF1-SHA-384, salt length 48) and WebPKI `rsa_pss_rsae_*` links. Its
/// `RSASSA-PSS-params` are read and validated per signature ([`rsa_pss_params`]).
pub const OID_RSASSA_PSS: &str = "1.2.840.113549.1.1.10";
/// `ecdsa-with-SHA256` (`1.2.840.10045.4.3.2`) — Intel SGX/TDX PCK chain & CRLs.
pub const OID_ECDSA_SHA256: &str = "1.2.840.10045.4.3.2";
/// `ecdsa-with-SHA384` (`1.2.840.10045.4.3.3`) — AWS Nitro Enclaves root/int/leaf chain.
pub const OID_ECDSA_SHA384: &str = "1.2.840.10045.4.3.3";
/// `id-Ed25519` (`1.3.101.112`, RFC 8410) — pqtlsn's offline test PKI and Ed25519 CAs.
pub const OID_ED25519: &str = "1.3.101.112";
/// `sha256WithRSAEncryption` (`1.2.840.113549.1.1.11`).
pub const OID_RSA_PKCS1_SHA256: &str = "1.2.840.113549.1.1.11";
/// `sha384WithRSAEncryption` (`1.2.840.113549.1.1.12`).
pub const OID_RSA_PKCS1_SHA384: &str = "1.2.840.113549.1.1.12";
/// `sha512WithRSAEncryption` (`1.2.840.113549.1.1.13`).
pub const OID_RSA_PKCS1_SHA512: &str = "1.2.840.113549.1.1.13";

/// Maximum X.509 certificate chain depth accepted (bounds DoS amplification).
pub const MAX_CHAIN_LEN: usize = 8;
/// Minimum RSA modulus length accepted for X.509 signatures (2048 bits).
const MIN_RSA_MODULUS_BYTES: usize = 256;
/// RFC 5280 `deltaCRLIndicator` extension OID (`2.5.29.27`).
const OID_DELTA_CRL_INDICATOR: &str = "2.5.29.27";
/// RFC 5280 `issuingDistributionPoint` extension OID (`2.5.29.28`).
const OID_ISSUING_DISTRIBUTION_POINT: &str = "2.5.29.28";

/// Errors returned when validating X.509 CRLs against a verified certificate path.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum CrlError {
    #[error("CRL parse: {0}")]
    Parse(String),
    #[error("CRL issuer does not match any CA certificate in the verified chain")]
    IssuerUnknown,
    #[error("CRL signature: {0}")]
    Signature(String),
    #[error("CRL not current: {0}")]
    NotCurrent(String),
    #[error("{cert} certificate is REVOKED by a configured CRL")]
    Revoked { cert: &'static str },
    #[error("no CRL covering the {cert} certificate is configured")]
    Missing { cert: &'static str },
}

/// Strictly parse one DER-encoded X.509 certificate, refusing trailing bytes.
pub fn parse_cert(der: &[u8]) -> Result<X509Certificate<'_>, String> {
    let (rest, cert) =
        X509Certificate::from_der(der).map_err(|e| format!("certificate parse: {e}"))?;
    if !rest.is_empty() {
        return Err("trailing bytes after certificate".into());
    }
    Ok(cert)
}

/// Decode all `CERTIFICATE` PEM blocks from `pem_bytes`, failing closed on malformed PEM or
/// non-`CERTIFICATE` labels.
pub fn pem_certs(pem_bytes: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let mut out = Vec::new();
    for block in x509_parser::pem::Pem::iter_from_buffer(pem_bytes) {
        let block = block.map_err(|e| format!("PEM parse: {e}"))?;
        if block.label != "CERTIFICATE" {
            return Err(format!(
                "PEM block label is {:?}, expected CERTIFICATE",
                block.label
            ));
        }
        out.push(block.contents);
    }
    Ok(out)
}

/// Decode a single PEM `CERTIFICATE` block to its DER bytes.
pub fn pem_cert_to_der(pem: &str, what: &str) -> Result<Vec<u8>, String> {
    let (_, block) = x509_parser::pem::parse_x509_pem(pem.as_bytes())
        .map_err(|e| format!("{what} PEM parse: {e}"))?;
    if block.label != "CERTIFICATE" {
        return Err(format!(
            "{what} PEM label is {:?}, expected CERTIFICATE",
            block.label
        ));
    }
    Ok(block.contents)
}

/// Extract the root certificate from a user-supplied file: a PEM bundle's last `CERTIFICATE`
/// block, or the whole file when DER-encoded. Validates that the result parses as X.509.
pub fn root_certificate(file: &[u8]) -> Result<Vec<u8>, String> {
    let der = if file.starts_with(b"-----BEGIN") {
        let mut certs = pem_certs(file)?;
        certs.pop().ok_or("no certificate in the PEM file")?
    } else {
        file.to_vec()
    };
    parse_cert(&der)?;
    Ok(der)
}

/// Extract an ECDSA P-384 verifying key from an X.509 certificate's `SubjectPublicKeyInfo`.
pub fn p384_key(cert: &X509Certificate<'_>) -> Result<p384::ecdsa::VerifyingKey, String> {
    p384::ecdsa::VerifyingKey::from_sec1_bytes(cert.public_key().subject_public_key.data.as_ref())
        .map_err(|e| format!("P-384 key: {e}"))
}

/// Extract an ECDSA P-256 verifying key from an X.509 certificate's `SubjectPublicKeyInfo`.
pub fn p256_key(cert: &X509Certificate<'_>) -> Result<p256::ecdsa::VerifyingKey, String> {
    p256::ecdsa::VerifyingKey::from_sec1_bytes(cert.public_key().subject_public_key.data.as_ref())
        .map_err(|e| format!("P-256 key: {e}"))
}

/// `id-sha256`, `id-sha384`, `id-sha512` (NIST hash OIDs, RFC 4055 §2.1).
const OID_HASH_SHA256: &str = "2.16.840.1.101.3.4.2.1";
const OID_HASH_SHA384: &str = "2.16.840.1.101.3.4.2.2";
const OID_HASH_SHA512: &str = "2.16.840.1.101.3.4.2.3";
/// `id-mgf1` (`1.2.840.113549.1.1.8`, RFC 8017 §B.2.1).
const OID_MGF1: &str = "1.2.840.113549.1.1.8";

/// The hash of an RSASSA-PSS signature, read from its `RSASSA-PSS-params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PssHash {
    Sha256,
    Sha384,
    Sha512,
}

impl PssHash {
    /// The digest length in bytes, which is also the only salt length accepted.
    pub const fn len(self) -> usize {
        match self {
            PssHash::Sha256 => 32,
            PssHash::Sha384 => 48,
            PssHash::Sha512 => 64,
        }
    }

    fn from_oid(oid: &str) -> Option<Self> {
        match oid {
            OID_HASH_SHA256 => Some(PssHash::Sha256),
            OID_HASH_SHA384 => Some(PssHash::Sha384),
            OID_HASH_SHA512 => Some(PssHash::Sha512),
            _ => None,
        }
    }
}

/// Read and validate the `RSASSA-PSS-params` (RFC 4055 §3.1) of an `id-RSASSA-PSS`
/// `AlgorithmIdentifier`. The parameters are mandatory and must name, explicitly:
///
/// * `hashAlgorithm` SHA-256, SHA-384 or SHA-512 (the RFC 4055 default, SHA-1, is refused);
/// * `maskGenAlgorithm` `id-mgf1` over the **same** hash;
/// * `saltLength` equal to the digest length (the profile of RFC 8446 `rsa_pss_*` and of the
///   WebPKI; RFC 4055 recommends it);
/// * `trailerField` 1.
///
/// Anything else fails closed, so the encoded parameters are both honoured and validated.
pub fn rsa_pss_params(alg: &AlgorithmIdentifier<'_>) -> Result<PssHash, String> {
    use x509_parser::signature_algorithm::SignatureAlgorithm;

    if alg.algorithm.to_id_string() != OID_RSASSA_PSS {
        return Err("not an id-RSASSA-PSS algorithm identifier".into());
    }
    let params = match SignatureAlgorithm::try_from(alg) {
        Ok(SignatureAlgorithm::RSASSA_PSS(params)) => params,
        _ => return Err("missing or malformed RSASSA-PSS-params".into()),
    };
    let Some(hash_alg) = params.hash_algorithm() else {
        return Err("RSASSA-PSS-params omit hashAlgorithm (SHA-1 default refused)".into());
    };
    let hash_oid = hash_alg.algorithm.to_id_string();
    let hash = PssHash::from_oid(&hash_oid)
        .ok_or_else(|| format!("RSASSA-PSS hashAlgorithm {hash_oid} is not SHA-256/384/512"))?;
    if params.mask_gen_algorithm_raw().is_none() {
        return Err("RSASSA-PSS-params omit maskGenAlgorithm (MGF1-SHA-1 default refused)".into());
    }
    let mgf = params
        .mask_gen_algorithm()
        .map_err(|e| format!("malformed RSASSA-PSS maskGenAlgorithm: {e}"))?;
    if mgf.mgf.to_id_string() != OID_MGF1 {
        return Err(format!("RSASSA-PSS maskGenAlgorithm {} is not MGF1", mgf.mgf));
    }
    if mgf.hash.to_id_string() != hash_oid {
        return Err(format!(
            "RSASSA-PSS MGF1 hash {} differs from the message hash {hash_oid}",
            mgf.hash
        ));
    }
    if params.salt_length() as usize != hash.len() {
        return Err(format!(
            "RSASSA-PSS saltLength {} differs from the {}-byte digest",
            params.salt_length(),
            hash.len()
        ));
    }
    if params.trailer_field() != 1 {
        return Err(format!(
            "RSASSA-PSS trailerField {} is not 1",
            params.trailer_field()
        ));
    }
    Ok(hash)
}

/// Verify an RSASSA-PSS signature with MGF1 over `hash` and salt length = digest length.
///
/// `issuer_spki` is the issuer's `SubjectPublicKeyInfo.subjectPublicKey` bit-string bytes
/// (PKCS#1 DER `RSAPublicKey`); `message` is the signed TBS DER; `signature` is the raw
/// signature. The modulus must be at least 2048 bits.
pub fn verify_rsa_pss(
    hash: PssHash,
    issuer_spki: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<(), String> {
    use rsa::pkcs1::DecodeRsaPublicKey;
    use rsa::pss::{Signature as PssSignature, VerifyingKey};
    use rsa::signature::Verifier;

    let pk = rsa::RsaPublicKey::from_pkcs1_der(issuer_spki)
        .map_err(|e| format!("issuer RSA public key (PKCS#1) decode: {e}"))?;
    if rsa::traits::PublicKeyParts::size(&pk) < MIN_RSA_MODULUS_BYTES {
        return Err(format!(
            "RSA modulus too small ({} bits, minimum {})",
            rsa::traits::PublicKeyParts::size(&pk) * 8,
            MIN_RSA_MODULUS_BYTES * 8
        ));
    }
    let sig =
        PssSignature::try_from(signature).map_err(|e| format!("PSS signature decode: {e}"))?;
    let salt = hash.len();
    let verified = match hash {
        PssHash::Sha256 => VerifyingKey::<Sha256>::new_with_salt_len(pk, salt).verify(message, &sig),
        PssHash::Sha384 => VerifyingKey::<Sha384>::new_with_salt_len(pk, salt).verify(message, &sig),
        PssHash::Sha512 => VerifyingKey::<Sha512>::new_with_salt_len(pk, salt).verify(message, &sig),
    };
    verified.map_err(|e| format!("RSA-PSS-{hash:?} signature verify FAILED: {e}"))
}

/// Verify an **RSASSA-PSS / SHA-384** signature (MGF1-SHA-384, salt 48): the AMD
/// ARK/ASK/VCEK/CRL profile, for callers that hold no `AlgorithmIdentifier`.
pub fn verify_rsa_pss_sha384(
    issuer_spki: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<(), String> {
    verify_rsa_pss(PssHash::Sha384, issuer_spki, message, signature)
}

/// Verify TBS DER bytes against `issuer`'s public key, dispatching strictly on the signature
/// `AlgorithmIdentifier`. For `id-RSASSA-PSS` the encoded parameters are read and validated
/// ([`rsa_pss_params`]). Fails closed on any unrecognized algorithm OID.
pub fn verify_tbs_signature(
    sig_alg: &AlgorithmIdentifier<'_>,
    issuer: &X509Certificate<'_>,
    tbs: &[u8],
    signature: &[u8],
) -> Result<(), String> {
    let sig_alg_oid = sig_alg.algorithm.to_id_string();
    match sig_alg_oid.as_str() {
        OID_RSASSA_PSS => verify_rsa_pss(
            rsa_pss_params(sig_alg)?,
            issuer.public_key().subject_public_key.data.as_ref(),
            tbs,
            signature,
        ),
        OID_ECDSA_SHA256 => {
            use p256::ecdsa::signature::Verifier;
            let vk = p256_key(issuer)?;
            let sig = p256::ecdsa::Signature::from_der(signature)
                .map_err(|e| format!("ECDSA-SHA256 DER signature decode: {e}"))?;
            vk.verify(tbs, &sig)
                .map_err(|e| format!("ECDSA-SHA256 signature verify FAILED: {e}"))
        }
        OID_ECDSA_SHA384 => {
            use p384::ecdsa::signature::Verifier;
            let vk = p384_key(issuer)?;
            let sig = p384::ecdsa::Signature::from_der(signature)
                .map_err(|e| format!("ECDSA-SHA384 DER signature decode: {e}"))?;
            vk.verify(tbs, &sig)
                .map_err(|e| format!("ECDSA-SHA384 signature verify FAILED: {e}"))
        }
        OID_ED25519 => {
            // RFC 8410 §6: the algorithm identifier has no parameters; the issuer key is a
            // 32-byte Ed25519 point under the same OID. Strict verification (RFC 8032 §5.1.7,
            // canonical `S`, no small-order `R` or key).
            if sig_alg.parameters.is_some() {
                return Err("Ed25519 signature algorithm carries parameters".into());
            }
            let spki = issuer.public_key();
            if spki.algorithm.algorithm.to_id_string() != OID_ED25519 {
                return Err("Ed25519 signature under a non-Ed25519 issuer key".into());
            }
            let key: [u8; 32] = spki
                .subject_public_key
                .data
                .as_ref()
                .try_into()
                .map_err(|_| "issuer Ed25519 key is not 32 bytes".to_string())?;
            let vk = ed25519_dalek::VerifyingKey::from_bytes(&key)
                .map_err(|e| format!("issuer Ed25519 key decode: {e}"))?;
            let sig = ed25519_dalek::Signature::from_slice(signature)
                .map_err(|e| format!("Ed25519 signature decode: {e}"))?;
            vk.verify_strict(tbs, &sig)
                .map_err(|e| format!("Ed25519 signature verify FAILED: {e}"))
        }
        OID_RSA_PKCS1_SHA256 => {
            use rsa::pkcs1::DecodeRsaPublicKey;
            use rsa::pkcs1v15::{Signature, VerifyingKey};
            use rsa::signature::Verifier;
            let pk =
                rsa::RsaPublicKey::from_pkcs1_der(issuer.public_key().subject_public_key.data.as_ref())
                    .map_err(|e| format!("issuer RSA key decode: {e}"))?;
            if rsa::traits::PublicKeyParts::size(&pk) < MIN_RSA_MODULUS_BYTES {
                return Err("issuer RSA key modulus below 2048 bits".into());
            }
            let sig = Signature::try_from(signature)
                .map_err(|e| format!("RSA-SHA256 signature decode: {e}"))?;
            VerifyingKey::<Sha256>::new(pk)
                .verify(tbs, &sig)
                .map_err(|e| format!("RSA-SHA256 signature verify FAILED: {e}"))
        }
        OID_RSA_PKCS1_SHA384 => {
            use rsa::pkcs1::DecodeRsaPublicKey;
            use rsa::pkcs1v15::{Signature, VerifyingKey};
            use rsa::signature::Verifier;
            let pk =
                rsa::RsaPublicKey::from_pkcs1_der(issuer.public_key().subject_public_key.data.as_ref())
                    .map_err(|e| format!("issuer RSA key decode: {e}"))?;
            if rsa::traits::PublicKeyParts::size(&pk) < MIN_RSA_MODULUS_BYTES {
                return Err("issuer RSA key modulus below 2048 bits".into());
            }
            let sig = Signature::try_from(signature)
                .map_err(|e| format!("RSA-SHA384 signature decode: {e}"))?;
            VerifyingKey::<Sha384>::new(pk)
                .verify(tbs, &sig)
                .map_err(|e| format!("RSA-SHA384 signature verify FAILED: {e}"))
        }
        OID_RSA_PKCS1_SHA512 => {
            use rsa::pkcs1::DecodeRsaPublicKey;
            use rsa::pkcs1v15::{Signature, VerifyingKey};
            use rsa::signature::Verifier;
            let pk =
                rsa::RsaPublicKey::from_pkcs1_der(issuer.public_key().subject_public_key.data.as_ref())
                    .map_err(|e| format!("issuer RSA key decode: {e}"))?;
            if rsa::traits::PublicKeyParts::size(&pk) < MIN_RSA_MODULUS_BYTES {
                return Err("issuer RSA key modulus below 2048 bits".into());
            }
            let sig = Signature::try_from(signature)
                .map_err(|e| format!("RSA-SHA512 signature decode: {e}"))?;
            VerifyingKey::<Sha512>::new(pk)
                .verify(tbs, &sig)
                .map_err(|e| format!("RSA-SHA512 signature verify FAILED: {e}"))
        }
        other => Err(format!("unsupported X.509 signature algorithm OID {other}")),
    }
}

/// Verify that an X.509 certificate is permitted to act as an end-entity signing leaf:
/// `BasicConstraints.cA` MUST be `false` (not a CA), and if a `KeyUsage` extension is present it
/// MUST permit `digitalSignature`.
pub fn check_end_entity_signing_leaf(cert: &X509Certificate<'_>) -> Result<(), String> {
    if cert.is_ca() {
        return Err("leaf certificate must not be a CA".into());
    }
    match cert.key_usage() {
        Ok(Some(ku)) if !ku.value.digital_signature() => {
            Err("leaf certificate KeyUsage does not permit digitalSignature".into())
        }
        Err(e) => Err(format!("malformed leaf KeyUsage extension: {e}")),
        _ => Ok(()),
    }
}

/// Verify that a CA certificate satisfies `BasicConstraints` (`cA = true`, `pathLenConstraint`
/// respected for `sub_ca_count` intermediate CAs below it) and, when `KeyUsage` is present,
/// permits `keyCertSign`.
pub fn check_ca_constraints(
    ca: &X509Certificate<'_>,
    sub_ca_count: usize,
) -> Result<(), String> {
    match ca.basic_constraints() {
        Ok(Some(bc)) => {
            if !bc.value.ca {
                return Err("issuer is not a CA".into());
            }
            if let Some(max_len) = bc.value.path_len_constraint {
                if sub_ca_count > max_len as usize {
                    return Err(format!(
                        "CA pathLenConstraint exceeded ({sub_ca_count} intermediate CAs > limit {max_len})"
                    ));
                }
            }
        }
        Ok(None) => return Err("issuer lacks BasicConstraints CA=true".into()),
        Err(e) => return Err(format!("malformed CA BasicConstraints extension: {e}")),
    }
    match ca.key_usage() {
        Ok(Some(ku)) if !ku.value.key_cert_sign() => {
            Err("CA KeyUsage does not permit keyCertSign".into())
        }
        Err(e) => Err(format!("malformed CA KeyUsage extension: {e}")),
        _ => Ok(()),
    }
}

/// Verify one certificate-chain link:
/// 1. `child.issuer() == issuer.subject()`.
/// 2. RFC 5280 §4.1.1.2: outer `signatureAlgorithm` equals `tbsCertificate.signature`.
/// 3. If `issuer` carries `KeyUsage`, it permits `keyCertSign`.
/// 4. `child`'s signature verifies under `issuer`'s public key.
pub fn verify_cert_link(
    child: &X509Certificate<'_>,
    issuer: &X509Certificate<'_>,
) -> Result<(), String> {
    if child.issuer() != issuer.subject() {
        return Err("issuer name does not match the next certificate's subject".into());
    }
    if child.signature_algorithm != child.tbs_certificate.signature {
        return Err(
            "certificate outer signatureAlgorithm does not match tbsCertificate.signature".into(),
        );
    }
    match issuer.key_usage() {
        Ok(Some(ku)) if !ku.value.key_cert_sign() => {
            return Err("issuer KeyUsage does not permit keyCertSign".into());
        }
        Err(e) => return Err(format!("malformed issuer KeyUsage extension: {e}")),
        _ => {}
    }
    verify_tbs_signature(
        &child.signature_algorithm,
        issuer,
        child.tbs_certificate.as_ref(),
        child.signature_value.data.as_ref(),
    )
}

/// Walk `chain` (leaf first, root last) once, verifying every link signature once and checking
/// certificate validity at every timestamp in `at_unix_times`:
/// 1. `1 <= chain.len() <= MAX_CHAIN_LEN` and root (`chain.last()`) is byte-identical to an anchor.
/// 2. Every certificate parses strictly and is valid at every `(label, unix_time)` in `at_unix_times`.
/// 3. Every issuer (root and intermediates) has `BasicConstraints` `cA = true`, respects
///    `pathLenConstraint`, and (when `KeyUsage` is present) sets `keyCertSign`.
/// 4. Every link (including root self-signature) matches issuer/subject DN, matches inner/outer
///    signature algorithms, and verifies cryptographically.
pub fn verify_chain_at_times(
    chain: &[&[u8]],
    anchors: &[Vec<u8>],
    at_unix_times: &[(Option<&str>, i64)],
) -> Result<(), String> {
    verify_path_at_times(chain, anchors, at_unix_times, check_attestation_extensions)
}

fn verify_path_at_times(
    chain: &[&[u8]],
    anchors: &[Vec<u8>],
    at_unix_times: &[(Option<&str>, i64)],
    check_extensions: fn(&X509Certificate<'_>, usize) -> Result<(), String>,
) -> Result<(), String> {
    if at_unix_times.is_empty() {
        return Err("no certificate verification time".into());
    }
    if chain.is_empty() {
        return Err("empty certificate chain".into());
    }
    if chain.len() > MAX_CHAIN_LEN {
        return Err(format!(
            "certificate chain length {} exceeds maximum {MAX_CHAIN_LEN}",
            chain.len()
        ));
    }
    let root = chain.last().ok_or("empty certificate chain")?;
    if !anchors.iter().any(|a| a.as_slice() == *root) {
        return Err("chain does not end at a pinned root".into());
    }
    let times: Vec<(Option<&str>, ASN1Time)> = at_unix_times
        .iter()
        .map(|&(label, ts)| {
            ASN1Time::from_timestamp(ts)
                .map(|t| (label, t))
                .map_err(|e| format!("verification time: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let parsed: Vec<X509Certificate<'_>> = chain
        .iter()
        .map(|d| parse_cert(d))
        .collect::<Result<Vec<_>, _>>()?;
    for (i, cert) in parsed.iter().enumerate() {
        if i + 1 < parsed.len() {
            check_extensions(cert, i)?;
        }
        for &(label, at) in &times {
            if !cert.validity().is_valid_at(at) {
                return Err(match label {
                    Some(lbl) => {
                        format!("{lbl}: certificate {i} is not valid at the verification time")
                    }
                    None => format!("certificate {i} is not valid at the verification time"),
                });
            }
        }
        let issuer_idx = if i + 1 < parsed.len() { i + 1 } else { i };
        let issuer = &parsed[issuer_idx];
        // Number of intermediate CA certificates strictly below `issuer` in the chain.
        let sub_ca_count = if i + 1 < parsed.len() { i } else { i.saturating_sub(1) };
        check_ca_constraints(issuer, sub_ca_count)
            .map_err(|e| format!("issuer of certificate {i}: {e}"))?;
        verify_cert_link(cert, issuer).map_err(|e| format!("chain link {i}: {e}"))?;
    }
    Ok(())
}

/// Walk `chain` (leaf first, root last) at a single timestamp `at_unix`.
pub fn verify_chain(chain: &[&[u8]], anchors: &[Vec<u8>], at_unix: i64) -> Result<(), String> {
    verify_chain_at_times(chain, anchors, &[(None, at_unix)])
}

// Attestation verifies signing and CA constraints. Only the TLS path evaluates names and server EKU.
pub(crate) fn check_attestation_extensions(cert: &X509Certificate<'_>, i: usize) -> Result<(), String> {
    check_extensions(cert, i, false)
}

/// RFC 5280 §4.2: refuse any certificate carrying a critical extension this module does not
/// evaluate. Evaluated: `basicConstraints`, `keyUsage`, `extendedKeyUsage`, `subjectAltName`,
/// `nameConstraints`, and the two key identifiers (which carry no constraint).
fn check_critical_extensions(cert: &X509Certificate<'_>, i: usize) -> Result<(), String> {
    check_extensions(cert, i, true)
}

fn check_extensions(cert: &X509Certificate<'_>, i: usize, tls: bool) -> Result<(), String> {
    use x509_parser::extensions::ParsedExtension as P;
    for ext in cert.extensions() {
        if !ext.critical {
            continue;
        }
        match ext.parsed_extension() {
            P::BasicConstraints(_)
            | P::KeyUsage(_)
            | P::SubjectKeyIdentifier(_)
            | P::AuthorityKeyIdentifier(_) => {}
            P::ExtendedKeyUsage(_) | P::SubjectAlternativeName(_) | P::NameConstraints(_) if tls => {}
            _ => {
                return Err(format!(
                    "certificate {i} carries an unhandled critical extension {}",
                    ext.oid
                ))
            }
        }
    }
    Ok(())
}

/// `extendedKeyUsage`, when present, must name `id-kp-serverAuth` or `anyExtendedKeyUsage`.
/// Applied to the leaf **and every intermediate CA** (EKU chaining, as the WebPKI does): an
/// intermediate restricted to `clientAuth` cannot vouch for a TLS server.
fn check_server_auth_eku(cert: &X509Certificate<'_>, i: usize) -> Result<(), String> {
    match cert.extended_key_usage() {
        Ok(None) => Ok(()),
        Ok(Some(eku)) if eku.value.server_auth || eku.value.any => Ok(()),
        Ok(Some(_)) => Err(format!(
            "certificate {i}'s extendedKeyUsage excludes serverAuth"
        )),
        Err(e) => Err(format!(
            "certificate {i} has a malformed extendedKeyUsage: {e}"
        )),
    }
}

/// RFC 5280 §4.2.1.10 `dNSName` subtree membership: `name` equals `base` or extends it by one
/// or more labels on the left. A `base` with a leading `.` admits proper subdomains only; an
/// empty `base` admits every name. ASCII case-insensitive.
fn dns_within(name: &str, base: &str) -> bool {
    if base.is_empty() {
        return true;
    }
    let (base, subdomains_only) = match base.strip_prefix('.') {
        Some(b) => (b, true),
        None => (base, false),
    };
    let (n, b) = (name.as_bytes(), base.as_bytes());
    if n.eq_ignore_ascii_case(b) {
        return !subdomains_only;
    }
    n.len() > b.len()
        && n[n.len() - b.len()..].eq_ignore_ascii_case(b)
        && n[n.len() - b.len() - 1] == b'.'
}

/// A `subjectAltName` `dNSName` as name constraints see it: a concrete host, or a `*.` wildcard
/// standing for one leftmost label over `suffix`. A `*` anywhere else is refused.
enum DnsSan<'a> {
    Host(&'a str),
    Wildcard { suffix: &'a str },
}

fn dns_san(name: &str) -> Result<DnsSan<'_>, String> {
    match name.strip_prefix("*.") {
        Some(suffix) if !suffix.contains('*') && !suffix.is_empty() => {
            Ok(DnsSan::Wildcard { suffix })
        }
        None if !name.contains('*') && !name.is_empty() => Ok(DnsSan::Host(name)),
        _ => Err(format!("malformed dNSName {name:?} under name constraints")),
    }
}

impl DnsSan<'_> {
    /// Every name this SAN can stand for lies within `base`.
    fn all_within(&self, base: &str) -> bool {
        match *self {
            DnsSan::Host(h) => dns_within(h, base),
            // `x.suffix` for every label `x`: within `base` iff `suffix` is `base` or below it
            // (a leading-dot `base` admits `x.base`, a proper subdomain, too).
            DnsSan::Wildcard { suffix } => {
                let stripped = base.strip_prefix('.').unwrap_or(base);
                base.is_empty() || dns_within(suffix, stripped)
            }
        }
    }

    /// Some name this SAN can stand for lies within `base`.
    fn any_within(&self, base: &str) -> bool {
        match *self {
            DnsSan::Host(h) => dns_within(h, base),
            DnsSan::Wildcard { suffix } => {
                if self.all_within(base) {
                    return true;
                }
                // `base` exactly one label below `suffix` is itself one of the `x.suffix`.
                if base.starts_with('.') {
                    return false;
                }
                base.split_once('.')
                    .is_some_and(|(label, parent)| !label.is_empty() && parent.eq_ignore_ascii_case(suffix))
            }
        }
    }
}

/// RFC 5280 §4.2.1.10 `iPAddress` subtree membership: `base` is address || mask (8 bytes for
/// IPv4, 32 for IPv6). An address of the other family is outside the subtree.
fn ip_within(ip: &[u8], base: &[u8]) -> Result<bool, String> {
    if base.len() != 8 && base.len() != 32 {
        return Err("malformed iPAddress name constraint".into());
    }
    let half = base.len() / 2;
    if ip.len() != half {
        return Ok(false);
    }
    Ok(ip
        .iter()
        .zip(&base[..half])
        .zip(&base[half..])
        .all(|((a, b), m)| a & m == b & m))
}

/// `x509-parser` reads each of `permittedSubtrees [0]` / `excludedSubtrees [1]` under `opt(..)`,
/// so a subtree list it cannot parse (e.g. an implicitly tagged `directoryName`) comes back as
/// *absent* and a critical constraint would silently become no constraint. Re-read the raw
/// extension value and require that exactly the fields present in the encoding were parsed,
/// and that at least one is present (RFC 5280 §4.2.1.10 forbids an empty `NameConstraints`).
fn name_constraints_fully_parsed(
    ca: &X509Certificate<'_>,
    nc: &x509_parser::extensions::NameConstraints<'_>,
) -> Result<(), String> {
    use x509_parser::extensions::ParsedExtension as P;
    let raw = ca
        .extensions()
        .iter()
        .find(|e| matches!(e.parsed_extension(), P::NameConstraints(_)))
        .ok_or("nameConstraints extension not found")?
        .value;
    let (tag, mut body, rest) = der_tlv(raw)?;
    if tag != 0x30 || !rest.is_empty() {
        return Err("not a single DER SEQUENCE".into());
    }
    let (mut saw_permitted, mut saw_excluded) = (false, false);
    while !body.is_empty() {
        let (tag, _, next) = der_tlv(body)?;
        match tag {
            0xA0 if !saw_permitted && !saw_excluded => saw_permitted = true,
            0xA1 if !saw_excluded => saw_excluded = true,
            other => return Err(format!("unexpected or out-of-order field tag {other:#04x}")),
        }
        body = next;
    }
    if !saw_permitted && !saw_excluded {
        return Err("empty NameConstraints".into());
    }
    if saw_permitted != nc.permitted_subtrees.is_some() || saw_excluded != nc.excluded_subtrees.is_some() {
        return Err("a subtree list is encoded but could not be parsed".into());
    }
    Ok(())
}

/// Enforce CA certificate `ca_idx`'s `nameConstraints` on every certificate `below` it (leaf
/// first). `dNSName` and `iPAddress` subtrees are evaluated against each certificate's
/// `subjectAltName` entries of that type: every name must lie in some permitted subtree of its
/// type (when the CA lists any) and in no excluded one. `rfc822Name` and `URI` subtrees fail
/// closed when a certificate below carries a name of that type; `directoryName` and the other
/// forms (which would constrain the subject DN every certificate has) fail closed outright.
/// Self-issued intermediates are exempt (RFC 5280 §6.1.3(b)); the leaf never is.
fn check_name_constraints(
    ca: &X509Certificate<'_>,
    ca_idx: usize,
    below: &[X509Certificate<'_>],
) -> Result<(), String> {
    use x509_parser::extensions::GeneralName as G;
    let nc = match ca.name_constraints() {
        Ok(None) => return Ok(()),
        Ok(Some(nc)) => nc.value,
        Err(e) => {
            return Err(format!(
                "CA certificate {ca_idx} has malformed nameConstraints: {e}"
            ))
        }
    };
    name_constraints_fully_parsed(ca, nc)
        .map_err(|e| format!("CA certificate {ca_idx} has malformed nameConstraints: {e}"))?;
    let permitted = nc.permitted_subtrees.as_deref().unwrap_or(&[]);
    let excluded = nc.excluded_subtrees.as_deref().unwrap_or(&[]);
    let (mut permitted_dns, mut excluded_dns) = (Vec::new(), Vec::new());
    let (mut permitted_ip, mut excluded_ip) = (Vec::new(), Vec::new());
    let mut constrains_mail_or_uri = false;
    for (subtree, is_permitted) in permitted
        .iter()
        .map(|s| (s, true))
        .chain(excluded.iter().map(|s| (s, false)))
    {
        match (&subtree.base, is_permitted) {
            (G::DNSName(d), true) => permitted_dns.push(*d),
            (G::DNSName(d), false) => excluded_dns.push(*d),
            (G::IPAddress(ip), true) => permitted_ip.push(*ip),
            (G::IPAddress(ip), false) => excluded_ip.push(*ip),
            (G::RFC822Name(_) | G::URI(_), _) => constrains_mail_or_uri = true,
            (other, _) => {
                return Err(format!(
                    "CA certificate {ca_idx} has a nameConstraint this verifier does not evaluate: {other:?}"
                ))
            }
        }
    }
    for (k, cert) in below.iter().enumerate() {
        if k > 0 && cert.subject().as_raw() == cert.issuer().as_raw() {
            continue;
        }
        let names = match cert.subject_alternative_name() {
            Ok(Some(san)) => san.value.general_names.clone(),
            Ok(None) => Vec::new(),
            Err(e) => return Err(format!("certificate {k} has a malformed subjectAltName: {e}")),
        };
        for name in &names {
            match name {
                G::DNSName(dns) => {
                    let san = dns_san(dns)?;
                    if !permitted_dns.is_empty() && !permitted_dns.iter().any(|b| san.all_within(b)) {
                        return Err(format!(
                            "certificate {k}'s dNSName {dns:?} is outside CA certificate {ca_idx}'s permitted subtrees"
                        ));
                    }
                    if excluded_dns.iter().any(|b| san.any_within(b)) {
                        return Err(format!(
                            "certificate {k}'s dNSName {dns:?} is in CA certificate {ca_idx}'s excluded subtrees"
                        ));
                    }
                }
                G::IPAddress(ip) => {
                    let mut inside = permitted_ip.is_empty();
                    for b in &permitted_ip {
                        inside |= ip_within(ip, b)?;
                    }
                    let mut barred = false;
                    for b in &excluded_ip {
                        barred |= ip_within(ip, b)?;
                    }
                    if !inside || barred {
                        return Err(format!(
                            "certificate {k}'s iPAddress violates CA certificate {ca_idx}'s name constraints"
                        ));
                    }
                }
                G::RFC822Name(_) | G::URI(_) if constrains_mail_or_uri => {
                    return Err(format!(
                        "certificate {k} carries an rfc822Name/URI under CA certificate {ca_idx}'s rfc822Name/URI constraints, which this verifier does not evaluate"
                    ));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// The WebPKI server-authentication policy over a path whose links [`verify_chain`] already
/// verified (leaf first, trust anchor last):
///
/// * no certificate below the anchor carries a critical extension this module does not
///   evaluate;
/// * the leaf and every intermediate permit `serverAuth` (or `anyExtendedKeyUsage`) whenever
///   they carry `extendedKeyUsage`;
/// * every CA's `nameConstraints` (the anchor's included) hold for every certificate below it.
pub fn check_server_auth_path(path: &[X509Certificate<'_>]) -> Result<(), String> {
    let Some(anchor) = path.len().checked_sub(1) else {
        return Err("empty certificate path".into());
    };
    for (i, cert) in path.iter().enumerate().take(anchor.max(1)) {
        check_critical_extensions(cert, i)?;
        check_server_auth_eku(cert, i)?;
    }
    for j in 1..path.len() {
        check_name_constraints(&path[j], j, &path[..j])?;
    }
    Ok(())
}

/// Build and verify a TLS server path from the certificates a server sent (leaf first) to one
/// of `anchors` at `at_unix`, then apply [`check_server_auth_path`].
///
/// Every prefix of `chain` is tried, shortest first: it is a candidate when its last
/// certificate is an anchor, or (appending that anchor) when an anchor's subject is its last
/// certificate's issuer. So a server that appends a cross-certificate toward a root the
/// verifier does not hold still verifies through the root it does hold, and certificates the
/// server sent beyond the anchor are ignored. The first candidate passing both checks wins.
pub fn verify_server_auth_chain(
    chain: &[&[u8]],
    anchors: &[Vec<u8>],
    at_unix: i64,
) -> Result<(), String> {
    if chain.is_empty() {
        return Err("empty certificate chain".into());
    }
    let parsed_anchors: Vec<(&[u8], X509Certificate<'_>)> = anchors
        .iter()
        .map(|a| parse_cert(a).map(|c| (a.as_slice(), c)))
        .collect::<Result<_, _>>()
        .map_err(|e| format!("trust anchor: {e}"))?;
    let mut last_err = String::from("no prefix of the chain ends at, or is issued by, a trust anchor");
    for k in 1..=chain.len().min(MAX_CHAIN_LEN) {
        let top_der = chain[k - 1];
        let top = parse_cert(top_der)?;
        let mut candidates: Vec<Vec<&[u8]>> = Vec::new();
        if parsed_anchors.iter().any(|(der, _)| *der == top_der) {
            candidates.push(chain[..k].to_vec());
        } else if k < MAX_CHAIN_LEN {
            for (der, anchor) in &parsed_anchors {
                if anchor.subject().as_raw() == top.issuer().as_raw() {
                    let mut c = chain[..k].to_vec();
                    c.push(*der);
                    candidates.push(c);
                }
            }
        }
        for candidate in candidates {
            let checked = verify_path_at_times(&candidate, anchors, &[(None, at_unix)], check_critical_extensions).and_then(|()| {
                let path = candidate
                    .iter()
                    .map(|d| parse_cert(d))
                    .collect::<Result<Vec<_>, _>>()?;
                check_server_auth_path(&path)
            });
            match checked {
                Ok(()) => return Ok(()),
                Err(e) => last_err = e,
            }
        }
    }
    Err(last_err)
}

/// Read one DER TLV with a single-byte tag: `(tag, contents, rest)`. Definite lengths only
/// (DER), minimal long-form lengths up to 4 bytes.
pub fn der_tlv(i: &[u8]) -> Result<(u8, &[u8], &[u8]), String> {
    if i.len() < 2 {
        return Err("truncated DER header".into());
    }
    let tag = i[0];
    let (len, hdr) = match i[1] {
        n if n < 0x80 => (n as usize, 2usize),
        0x80 => return Err("indefinite length is not DER".into()),
        n => {
            let k = (n & 0x7f) as usize;
            if k > 4 || i.len() < 2 + k {
                return Err("bad DER long-form length".into());
            }
            let mut len = 0usize;
            for &b in &i[2..2 + k] {
                len = (len << 8) | b as usize;
            }
            if len < 0x80 || i[2] == 0 {
                return Err("non-minimal DER length".into());
            }
            (len, 2 + k)
        }
    };
    let end = hdr.checked_add(len).ok_or("DER length overflow")?;
    if i.len() < end {
        return Err("DER contents truncated".into());
    }
    Ok((tag, &i[hdr..end], &i[end..]))
}

/// Extract the signed-TBS DER bytes of a DER `CertificateList` (its first inner SEQUENCE).
pub fn crl_tbs_der(crl_der: &[u8]) -> Result<&[u8], String> {
    let (tag, outer, rest_outer) = der_tlv(crl_der)?;
    if tag != 0x30 || !rest_outer.is_empty() {
        return Err("CRL is not a single DER SEQUENCE".into());
    }
    let (tag, _, rest) = der_tlv(outer)?;
    if tag != 0x30 {
        return Err("CRL tbsCertList is not a SEQUENCE".into());
    }
    Ok(&outer[..outer.len() - rest.len()])
}

/// Verify a DER X.509 CRL against an already-verified certificate chain (leaf first, root last).
///
/// Returns the positions in `chain` of the CAs that issued it: those whose subject is
/// `crl.issuer()`, whose `KeyUsage` permits `cRLSign` and under whose key the CRL's signature
/// verifies. At least one must. Enforces `thisUpdate <= at <= nextUpdate` (refusing
/// missing or expired `nextUpdate`), and refuses if the immediate child certificate's serial
/// appears on the CRL.
pub fn verify_crl_against_chain(
    crl_der: &[u8],
    chain: &[(&'static str, &X509Certificate<'_>)],
    at: ASN1Time,
) -> Result<Vec<usize>, CrlError> {
    let (rest, crl) =
        CertificateRevocationList::from_der(crl_der).map_err(|e| CrlError::Parse(e.to_string()))?;
    if !rest.is_empty() {
        return Err(CrlError::Parse("trailing bytes after CRL".into()));
    }

    // RFC 5280 §5.1.1.2: outer CRL signatureAlgorithm must match tbsCertList.signature.
    if crl.signature_algorithm != crl.tbs_cert_list.signature {
        return Err(CrlError::Signature(
            "CRL outer signatureAlgorithm does not match tbsCertList.signature".into(),
        ));
    }
    // Fail closed on Delta CRLs and partitioned/indirect IssuingDistributionPoint CRLs, which
    // only cover a subset of revoked serials and must not silently clear revocation checks.
    for ext in crl.extensions() {
        let oid = ext.oid.to_id_string();
        if oid == OID_DELTA_CRL_INDICATOR {
            return Err(CrlError::Parse("delta CRLs are not supported".into()));
        }
        if oid == OID_ISSUING_DISTRIBUTION_POINT && ext.critical {
            return Err(CrlError::Parse(
                "critical IssuingDistributionPoint partitioned/indirect CRL is not supported".into(),
            ));
        }
    }

    if crl.last_update() > at {
        return Err(CrlError::NotCurrent("thisUpdate is in the future".into()));
    }
    match crl.next_update() {
        None => return Err(CrlError::NotCurrent("no nextUpdate".into())),
        Some(n) if n < at => {
            return Err(CrlError::NotCurrent(format!("nextUpdate {n} has passed")));
        }
        Some(_) => {}
    }

    let tbs = crl_tbs_der(crl_der).map_err(CrlError::Signature)?;

    // Two CAs of a chain may share a name, so a name match alone does not make a CA the issuer.
    let mut issuers = Vec::new();
    let mut last_sig_err: Option<String> = None;
    for i in 1..chain.len() {
        if crl.issuer() != chain[i].1.subject() {
            continue;
        }
        let issuer = chain[i].1;
        let subject = chain[i - 1].1;
        let subject_name = chain[i - 1].0;
        match issuer.key_usage() {
            Ok(Some(ku)) if !ku.value.crl_sign() => {
                last_sig_err = Some("CRL issuer KeyUsage does not permit cRLSign".into());
                continue;
            }
            Err(e) => {
                last_sig_err = Some(format!("malformed CRL issuer KeyUsage extension: {e}"));
                continue;
            }
            _ => {}
        }
        match verify_tbs_signature(
            &crl.signature_algorithm,
            issuer,
            tbs,
            crl.signature_value.data.as_ref(),
        ) {
            Ok(()) => {
                issuers.push(i);
                if crl
                    .iter_revoked_certificates()
                    .any(|r| r.user_certificate == subject.serial)
                {
                    return Err(CrlError::Revoked { cert: subject_name });
                }
            }
            Err(e) => {
                last_sig_err = Some(e);
            }
        }
    }
    if issuers.is_empty() {
        return match last_sig_err {
            Some(e) => Err(CrlError::Signature(e)),
            None => Err(CrlError::IssuerUnknown),
        };
    }
    Ok(issuers)
}

/// Verify a set of DER CRLs against an already-verified chain, optionally requiring complete
/// revocation coverage for every non-root certificate. With `require_complete`, each issuer in
/// `chain[1..]` must have signed at least one supplied CRL (a CRL that only carries its name does
/// not count), so an ARK/root CRL alone cannot leave the VCEK/PCK leaf unchecked. Every supplied CRL is still fully checked
/// for issuer signature, currency, supported scope, and immediate-child serial membership.
pub fn verify_crls_against_chain(
    crls: &[Vec<u8>],
    chain: &[(&'static str, &X509Certificate<'_>)],
    at: ASN1Time,
    require_complete: bool,
) -> Result<(), CrlError> {
    if chain.is_empty() {
        return Err(CrlError::Parse("empty certificate chain".into()));
    }
    let mut covered = vec![false; chain.len()];
    for crl in crls {
        for i in verify_crl_against_chain(crl, chain, at)? {
            covered[i] = true;
        }
    }
    match (1..chain.len()).find(|&i| require_complete && !covered[i]) {
        Some(i) => Err(CrlError::Missing { cert: chain[i - 1].0 }),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tlv(tag: u8, content: &[u8]) -> Vec<u8> {
        let mut out = vec![tag];
        match content.len() {
            n if n < 0x80 => out.push(n as u8),
            n if n < 0x100 => out.extend_from_slice(&[0x81, n as u8]),
            n => out.extend_from_slice(&[0x82, (n >> 8) as u8, n as u8]),
        }
        out.extend_from_slice(content);
        out
    }

    const OID_PSS: &[u8] = &[0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0A];
    const OID_MGF1_DER: &[u8] = &[0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x08];
    const SHA1: &[u8] = &[0x06, 0x05, 0x2B, 0x0E, 0x03, 0x02, 0x1A];

    fn sha2(n: u8) -> Vec<u8> {
        vec![0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, n]
    }

    fn hash_alg(oid: &[u8]) -> Vec<u8> {
        tlv(0x30, &[oid, &[0x05, 0x00][..]].concat())
    }

    /// `AlgorithmIdentifier { id-RSASSA-PSS, RSASSA-PSS-params }` with each field optional.
    fn pss_alg(hash: Option<&[u8]>, mgf_hash: Option<&[u8]>, salt: Option<u8>, trailer: Option<u8>) -> Vec<u8> {
        let mut params = Vec::new();
        if let Some(h) = hash {
            params.extend(tlv(0xA0, &hash_alg(h)));
        }
        if let Some(h) = mgf_hash {
            params.extend(tlv(0xA1, &tlv(0x30, &[OID_MGF1_DER, &hash_alg(h)[..]].concat())));
        }
        if let Some(s) = salt {
            params.extend(tlv(0xA2, &[0x02, 0x01, s]));
        }
        if let Some(t) = trailer {
            params.extend(tlv(0xA3, &[0x02, 0x01, t]));
        }
        tlv(0x30, &[OID_PSS, &tlv(0x30, &params)[..]].concat())
    }

    fn params_of(der: &[u8]) -> Result<PssHash, String> {
        let (rest, alg) = AlgorithmIdentifier::from_der(der).expect("algorithm identifier");
        assert!(rest.is_empty());
        rsa_pss_params(&alg)
    }

    #[test]
    fn rsa_pss_params_are_read_from_the_encoding_and_validated() {
        let (s256, s384, s512) = (sha2(1), sha2(2), sha2(3));
        // The three profiles are read from the parameters, not assumed.
        assert_eq!(params_of(&pss_alg(Some(&s256), Some(&s256), Some(32), None)), Ok(PssHash::Sha256));
        assert_eq!(params_of(&pss_alg(Some(&s384), Some(&s384), Some(48), Some(1))), Ok(PssHash::Sha384));
        assert_eq!(params_of(&pss_alg(Some(&s512), Some(&s512), Some(64), None)), Ok(PssHash::Sha512));
        // Salt other than the digest length; MGF1 over another hash; the SHA-1 defaults
        // (omitted hashAlgorithm, omitted maskGenAlgorithm, explicit SHA-1); a bad trailer.
        assert!(params_of(&pss_alg(Some(&s256), Some(&s256), Some(20), None)).is_err());
        assert!(params_of(&pss_alg(Some(&s384), Some(&s384), Some(32), None)).is_err());
        assert!(params_of(&pss_alg(Some(&s256), Some(&s384), Some(32), None)).is_err());
        assert!(params_of(&pss_alg(None, Some(&s256), Some(32), None)).is_err());
        assert!(params_of(&pss_alg(Some(&s256), None, Some(32), None)).is_err());
        assert!(params_of(&pss_alg(Some(SHA1), Some(SHA1), Some(20), None)).is_err());
        assert!(params_of(&pss_alg(Some(&s256), Some(&s256), Some(32), Some(2))).is_err());
        // An id-RSASSA-PSS identifier with no parameters at all.
        assert!(params_of(&tlv(0x30, OID_PSS)).is_err());
    }

    #[test]
    fn rsa_pss_sha256_and_sha512_links_verify_only_under_their_own_hash() {
        use rsa::pkcs1::EncodeRsaPublicKey;
        use rsa::pss::SigningKey;
        use rsa::signature::{RandomizedSigner, SignatureEncoding};

        let mut rng = rand::thread_rng();
        let sk = rsa::RsaPrivateKey::new(&mut rng, 2048).expect("rsa keygen");
        let spki = sk.to_public_key().to_pkcs1_der().unwrap().as_bytes().to_vec();
        let tbs = b"stand-in TBS DER for a WebPKI rsa_pss_rsae link";
        let sig256 = SigningKey::<Sha256>::new(sk.clone()).sign_with_rng(&mut rng, tbs).to_vec();
        let sig512 = SigningKey::<Sha512>::new(sk).sign_with_rng(&mut rng, tbs).to_vec();
        verify_rsa_pss(PssHash::Sha256, &spki, tbs, &sig256).expect("PSS-SHA256 verifies");
        verify_rsa_pss(PssHash::Sha512, &spki, tbs, &sig512).expect("PSS-SHA512 verifies");
        // The old verifier treated every PSS link as SHA-384/48: neither verifies that way.
        assert!(verify_rsa_pss(PssHash::Sha384, &spki, tbs, &sig256).is_err());
        assert!(verify_rsa_pss(PssHash::Sha384, &spki, tbs, &sig512).is_err());
        assert!(verify_rsa_pss(PssHash::Sha512, &spki, tbs, &sig256).is_err());
    }

    #[test]
    fn dns_name_constraint_membership_follows_rfc5280() {
        assert!(dns_within("api.oracle.example", "oracle.example"));
        assert!(dns_within("oracle.example", "oracle.example"));
        assert!(dns_within("API.Oracle.Example", "oracle.example"));
        assert!(!dns_within("oracle.example", ".oracle.example"));
        assert!(dns_within("a.oracle.example", ".oracle.example"));
        assert!(!dns_within("evilracle.example", "oracle.example"));
        assert!(!dns_within("oracle.example.net", "oracle.example"));
        assert!(dns_within("anything.example", ""));
        let wild = DnsSan::Wildcard { suffix: "cdn.oracle.example" };
        assert!(wild.all_within("oracle.example"));
        assert!(wild.all_within("cdn.oracle.example"));
        assert!(!wild.all_within("eu.cdn.oracle.example"));
        assert!(wild.any_within("eu.cdn.oracle.example"));
        assert!(!wild.any_within("a.eu.cdn.oracle.example"));
        assert!(!wild.any_within("other.example"));
        assert!(dns_san("a*.oracle.example").is_err());
        assert_eq!(ip_within(&[10, 1, 2, 3], &[10, 0, 0, 0, 255, 0, 0, 0]), Ok(true));
        assert_eq!(ip_within(&[11, 1, 2, 3], &[10, 0, 0, 0, 255, 0, 0, 0]), Ok(false));
        assert_eq!(ip_within(&[0; 16], &[10, 0, 0, 0, 255, 0, 0, 0]), Ok(false));
        assert!(ip_within(&[10, 1, 2, 3], &[10, 0, 0]).is_err());
    }

    /// A root → intermediate → leaf WebPKI path built with `rcgen`, with hooks to shape the
    /// intermediate and the leaf. Returns `(chain leaf-first without the root, root DER)`.
    fn webpki_path(
        root_nc: Option<rcgen::NameConstraints>,
        shape_int: impl FnOnce(&mut rcgen::CertificateParams),
        leaf_dns: &str,
        shape_leaf: impl FnOnce(&mut rcgen::CertificateParams),
    ) -> (Vec<Vec<u8>>, Vec<u8>) {
        use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose};
        let alg = &rcgen::PKCS_ECDSA_P256_SHA256;
        let rk = KeyPair::generate_for(alg).unwrap();
        let mut rp = CertificateParams::new(Vec::<String>::new()).unwrap();
        rp.distinguished_name.push(DnType::CommonName, "webpki root");
        rp.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        rp.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        rp.name_constraints = root_nc;
        let root = rp.self_signed(&rk).unwrap();

        let ik = KeyPair::generate_for(alg).unwrap();
        let mut ip = CertificateParams::new(Vec::<String>::new()).unwrap();
        ip.distinguished_name.push(DnType::CommonName, "webpki intermediate");
        ip.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
        ip.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        shape_int(&mut ip);
        let int = ip.signed_by(&ik, &Issuer::from_params(&rp, &rk)).unwrap();

        let lk = KeyPair::generate_for(alg).unwrap();
        let mut lp = CertificateParams::new(vec![leaf_dns.to_string()]).unwrap();
        lp.distinguished_name.push(DnType::CommonName, leaf_dns);
        lp.key_usages = vec![KeyUsagePurpose::DigitalSignature];
        shape_leaf(&mut lp);
        let leaf = lp.signed_by(&lk, &Issuer::from_params(&ip, &ik)).unwrap();
        (vec![leaf.der().to_vec(), int.der().to_vec()], root.der().to_vec())
    }

    fn server_auth(chain: &[Vec<u8>], root: &[u8]) -> Result<(), String> {
        let refs: Vec<&[u8]> = chain.iter().map(Vec::as_slice).collect();
        verify_server_auth_chain(&refs, &[root.to_vec()], 1_800_000_000)
    }

    #[test]
    fn server_auth_chain_accepts_a_plain_path_with_or_without_the_root() {
        let (chain, root) = webpki_path(None, |_| {}, "api.oracle.example", |_| {});
        server_auth(&chain, &root).expect("leaf + intermediate, root appended from the anchors");
        let mut with_root = chain.clone();
        with_root.push(root.clone());
        server_auth(&with_root, &root).expect("leaf + intermediate + anchor");
        // A trailing certificate past the anchor (a cross-certificate toward a root this
        // verifier does not hold) is ignored rather than refusing the good path.
        let (_, stranger) = webpki_path(None, |_| {}, "unrelated.example", |_| {});
        with_root.push(stranger.clone());
        server_auth(&with_root, &root).expect("cross-certificate past the anchor");
        // The chain does not reach an anchor the verifier holds.
        assert!(server_auth(&chain, &stranger).is_err());
    }

    #[test]
    fn server_auth_eku_chains_through_the_intermediate() {
        use rcgen::ExtendedKeyUsagePurpose as Eku;
        let (ok, root) = webpki_path(None, |i| i.extended_key_usages = vec![Eku::ServerAuth], "a.example", |l| {
            l.extended_key_usages = vec![Eku::ServerAuth]
        });
        server_auth(&ok, &root).expect("serverAuth intermediate and leaf");
        let (any, root) = webpki_path(None, |i| i.extended_key_usages = vec![Eku::Any], "a.example", |_| {});
        server_auth(&any, &root).expect("anyExtendedKeyUsage intermediate");
        // An intermediate restricted to clientAuth cannot vouch for a TLS server, even though
        // every link verifies and the leaf itself names serverAuth.
        let (client_int, root) = webpki_path(
            None,
            |i| i.extended_key_usages = vec![Eku::ClientAuth],
            "a.example",
            |l| l.extended_key_usages = vec![Eku::ServerAuth],
        );
        let err = server_auth(&client_int, &root).unwrap_err();
        assert!(err.contains("certificate 1") && err.contains("serverAuth"), "{err}");
        let (client_leaf, root) =
            webpki_path(None, |_| {}, "a.example", |l| l.extended_key_usages = vec![Eku::ClientAuth]);
        let err = server_auth(&client_leaf, &root).unwrap_err();
        assert!(err.contains("certificate 0") && err.contains("serverAuth"), "{err}");
    }

    #[test]
    fn server_auth_enforces_name_constraints_from_the_anchor_and_intermediates() {
        use rcgen::{GeneralSubtree, NameConstraints};
        let permit = |d: &str| NameConstraints {
            permitted_subtrees: vec![GeneralSubtree::DnsName(d.into())],
            excluded_subtrees: vec![],
        };
        let exclude = |d: &str| NameConstraints {
            permitted_subtrees: vec![],
            excluded_subtrees: vec![GeneralSubtree::DnsName(d.into())],
        };
        // Anchor permits oracle.example: a leaf inside verifies, one outside does not.
        let (inside, root) = webpki_path(Some(permit("oracle.example")), |_| {}, "api.oracle.example", |_| {});
        server_auth(&inside, &root).expect("leaf within the anchor's permitted subtree");
        let (outside, root) = webpki_path(Some(permit("oracle.example")), |_| {}, "evilracle.example", |_| {});
        let err = server_auth(&outside, &root).unwrap_err();
        assert!(err.contains("permitted subtrees"), "{err}");
        // A wildcard leaf must lie wholly inside the permitted subtree.
        let (wild, root) = webpki_path(Some(permit("oracle.example")), |_| {}, "*.oracle.example", |_| {});
        server_auth(&wild, &root).expect("wildcard under the permitted subtree");
        let (wild_out, root) = webpki_path(Some(permit("api.oracle.example")), |_| {}, "*.oracle.example", |_| {});
        assert!(server_auth(&wild_out, &root).is_err());
        // Intermediate's excluded subtree, including through a wildcard that can name it.
        let (barred, root) =
            webpki_path(None, |i| i.name_constraints = Some(exclude("internal.oracle.example")), "x.internal.oracle.example", |_| {});
        let err = server_auth(&barred, &root).unwrap_err();
        assert!(err.contains("excluded subtrees"), "{err}");
        let (wild_barred, root) =
            webpki_path(None, |i| i.name_constraints = Some(exclude("internal.oracle.example")), "*.oracle.example", |_| {});
        assert!(server_auth(&wild_barred, &root).is_err());
        // A directoryName subtree. rcgen 0.14 encodes it IMPLICITLY tagged (the CHOICE `Name` needs
        // EXPLICIT [4]), which x509-parser cannot parse and reports as an absent subtree list: a
        // critical constraint read as none. The raw-encoding cross-check refuses it. (A well-formed
        // directoryName subtree is refused too, as a form this verifier does not evaluate.)
        let (dn, root) = webpki_path(
            None,
            |i| {
                let mut name = rcgen::DistinguishedName::new();
                name.push(rcgen::DnType::OrganizationName, "Oracle");
                i.name_constraints = Some(NameConstraints {
                    permitted_subtrees: vec![GeneralSubtree::DirectoryName(name)],
                    excluded_subtrees: vec![],
                });
            },
            "api.oracle.example",
            |_| {},
        );
        let err = server_auth(&dn, &root).unwrap_err();
        assert!(err.contains("could not be parsed"), "{err}");
    }

    #[test]
    fn attestation_checks_critical_extensions_and_inclusive_validity() {
        use crate::snp_chain::{SnpChainError, SnpProduct, SnpTrust, verify_snp_cert_chain_at};
        let extension = |critical| {
            let mut ext = rcgen::CustomExtension::from_oid_content(&[1, 3, 6, 1, 4, 1, 55555, 1], vec![5, 0]);
            ext.set_criticality(critical);
            ext
        };
        for index in 0..=1 {
            let (path, root) = webpki_path(
                None,
                |ca| if index == 1 { ca.custom_extensions.push(extension(true)) },
                "a.example",
                |leaf| if index == 0 { leaf.custom_extensions.push(extension(true)) },
            );
            let chain = [path[0].as_slice(), &path[1], &root];
            let err = verify_chain(&chain, std::slice::from_ref(&root), 1_800_000_000).unwrap_err();
            assert!(err.contains(&format!("certificate {index}")) && err.contains("critical"), "{err}");
            let trust = SnpTrust { ark_der: root, ask_der: path[1].clone(), product: SnpProduct::Milan, crls: vec![] };
            assert!(matches!(
                verify_snp_cert_chain_at(&path[0], &trust, 1_800_000_000),
                Err(SnpChainError::Parse { what: "critical certificate extension", .. })
            ));
        }
        let (path, root) = webpki_path(None, |_| {}, "a.example", |l| l.custom_extensions.push(extension(false)));
        let chain = [path[0].as_slice(), &path[1], &root];
        let anchors = std::slice::from_ref(&root);
        assert!(verify_chain_at_times(&chain, anchors, &[]).is_err());
        let leaf = parse_cert(&path[0]).unwrap();
        let start = leaf.validity().not_before.timestamp();
        let end = leaf.validity().not_after.timestamp();
        verify_chain_at_times(&chain, anchors, &[(None, start), (None, end)]).unwrap();
        assert!(verify_chain(&chain, anchors, start - 1).is_err());
        assert!(verify_chain(&chain, anchors, end + 1).is_err());
    }

    #[test]
    fn server_auth_refuses_unhandled_critical_extensions_below_the_anchor() {
        let critical = || {
            let mut ext = rcgen::CustomExtension::from_oid_content(&[1, 3, 6, 1, 4, 1, 55555, 1], vec![0x05, 0x00]);
            ext.set_criticality(true);
            ext
        };
        let (leaf_crit, root) = webpki_path(None, |_| {}, "a.example", |l| l.custom_extensions.push(critical()));
        let err = server_auth(&leaf_crit, &root).unwrap_err();
        assert!(err.contains("certificate 0") && err.contains("critical"), "{err}");
        let (int_crit, root) = webpki_path(None, |i| i.custom_extensions.push(critical()), "a.example", |_| {});
        let err = server_auth(&int_crit, &root).unwrap_err();
        assert!(err.contains("certificate 1") && err.contains("critical"), "{err}");
        // The same extension, non-critical, is ignored as RFC 5280 requires.
        let (non_crit, root) = webpki_path(
            None,
            |_| {},
            "a.example",
            |l| l.custom_extensions.push(rcgen::CustomExtension::from_oid_content(&[1, 3, 6, 1, 4, 1, 55555, 1], vec![0x05, 0x00])),
        );
        server_auth(&non_crit, &root).expect("non-critical unknown extension");
    }

    /// A leaf under two CAs that share the name `twin`; `inner_signs_crls` is the inner CA's `cRLSign`.
    /// Returns the chain (leaf first) and a CRL under each CA's key, inner then outer.
    fn twin_named_chain(inner_signs_crls: bool, outer_revokes: &[u64]) -> ([Vec<u8>; 3], Vec<u8>, Vec<u8>) {
        use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose, SerialNumber};
        let ca = |serial: u64, usages: Vec<KeyUsagePurpose>| {
            let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
            p.distinguished_name.push(DnType::CommonName, "twin");
            p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
            p.key_usages = usages;
            p.serial_number = Some(SerialNumber::from(serial));
            p
        };
        let both = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        let key = || KeyPair::generate_for(&rcgen::PKCS_ECDSA_P384_SHA384).unwrap();
        let (outer_key, inner_key, leaf_key) = (key(), key(), key());
        let outer = ca(1, both.clone());
        let inner = ca(2, if inner_signs_crls { both } else { vec![KeyUsagePurpose::KeyCertSign] });
        let mut leaf = CertificateParams::new(Vec::<String>::new()).unwrap();
        leaf.distinguished_name.push(DnType::CommonName, "leaf");
        leaf.serial_number = Some(SerialNumber::from(3u64));
        let chain = [
            leaf.signed_by(&leaf_key, &Issuer::from_params(&inner, &inner_key)).unwrap().der().to_vec(),
            inner.signed_by(&inner_key, &Issuer::from_params(&outer, &outer_key)).unwrap().der().to_vec(),
            outer.self_signed(&outer_key).unwrap().der().to_vec(),
        ];
        // Both CRLs carry the same issuer name; `sign_crl` needs a `cRLSign` issuer to sign at all.
        let signer = ca(9, vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign]);
        let inner_crl = crate::synthetic::sign_crl(&signer, &inner_key, &[], 2090);
        let outer_crl = crate::synthetic::sign_crl(&signer, &outer_key, outer_revokes, 2090);
        (chain, inner_crl, outer_crl)
    }

    fn check_crls(chain: &[Vec<u8>; 3], crls: &[Vec<u8>]) -> Result<(), CrlError> {
        let certs: Vec<_> = chain.iter().map(|d| parse_cert(d).unwrap()).collect();
        let named = [("leaf", &certs[0]), ("inner", &certs[1]), ("outer", &certs[2])];
        verify_crls_against_chain(crls, &named, ASN1Time::from_timestamp(1_800_000_000).unwrap(), true)
    }

    #[test]
    fn a_crl_covers_the_ca_that_signed_it_and_no_other_of_its_name() {
        let (chain, inner_crl, outer_crl) = twin_named_chain(true, &[]);
        check_crls(&chain, &[inner_crl.clone(), outer_crl.clone()]).expect("a CRL from each CA");
        // The outer CA's CRL names the inner CA too, and says nothing of the leaf.
        assert!(matches!(check_crls(&chain, std::slice::from_ref(&outer_crl)), Err(CrlError::Missing { cert: "leaf" })));
        assert!(matches!(check_crls(&chain, &[inner_crl]), Err(CrlError::Missing { cert: "inner" })));
    }

    #[test]
    fn a_namesake_without_crl_sign_does_not_hide_the_issuer() {
        // The inner CA may not sign CRLs. The outer one's is still read, and it revokes the inner CA.
        let (chain, _, outer_crl) = twin_named_chain(false, &[2]);
        assert!(matches!(check_crls(&chain, &[outer_crl]), Err(CrlError::Revoked { cert: "inner" })));
        let (chain, inner_crl, _) = twin_named_chain(false, &[]);
        assert!(matches!(check_crls(&chain, &[inner_crl]), Err(CrlError::Signature(_))));
    }
}
