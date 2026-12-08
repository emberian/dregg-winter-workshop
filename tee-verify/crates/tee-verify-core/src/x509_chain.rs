// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust X.509 certificate-chain and CRL verification primitives.
//!
//! Dispatches signature verification explicitly by OID (fail-closed on any unsupported
//! algorithm), covering every algorithm used by AMD SEV-SNP (RSASSA-PSS-SHA384), AWS Nitro
//! Enclaves (ECDSA-P384-SHA384), Intel TDX DCAP (ECDSA-P256-SHA256), and standard RSA
//! PKCS#1 v1.5 roots, without requiring native C/assembly crypto backends.

use sha2::{Sha256, Sha384, Sha512};
use thiserror::Error;
use x509_parser::prelude::*;

/// `id-RSASSA-PSS` (`1.2.840.113549.1.1.10`) — AMD ARK/ASK/VCEK/CRL signing algorithm
/// (RSA-4096, MGF1-SHA-384, salt length 48).
pub const OID_RSASSA_PSS: &str = "1.2.840.113549.1.1.10";
/// `ecdsa-with-SHA256` (`1.2.840.10045.4.3.2`) — Intel SGX/TDX PCK chain & CRLs.
pub const OID_ECDSA_SHA256: &str = "1.2.840.10045.4.3.2";
/// `ecdsa-with-SHA384` (`1.2.840.10045.4.3.3`) — AWS Nitro Enclaves root/int/leaf chain.
pub const OID_ECDSA_SHA384: &str = "1.2.840.10045.4.3.3";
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

/// Verify an **RSASSA-PSS / SHA-384** signature (AMD ARK/ASK/VCEK/CRL algorithm).
///
/// `issuer_spki` is the issuer's `SubjectPublicKeyInfo.subjectPublicKey` bit-string bytes
/// (PKCS#1 DER `RSAPublicKey`); `message` is the signed TBS DER; `signature` is the raw
/// signature. Uses SHA-384 with MGF1-SHA-384 and salt length 48 (digest length).
pub fn verify_rsa_pss_sha384(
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
    let vk = VerifyingKey::<Sha384>::new(pk);
    let sig =
        PssSignature::try_from(signature).map_err(|e| format!("PSS signature decode: {e}"))?;
    vk.verify(message, &sig)
        .map_err(|e| format!("RSA-PSS-SHA384 signature verify FAILED: {e}"))
}

/// Verify TBS DER bytes against `issuer`'s public key, dispatching strictly on `sig_alg_oid`.
/// Fails closed on any unrecognized algorithm OID.
pub fn verify_tbs_signature(
    sig_alg_oid: &str,
    issuer: &X509Certificate<'_>,
    tbs: &[u8],
    signature: &[u8],
) -> Result<(), String> {
    match sig_alg_oid {
        OID_RSASSA_PSS => verify_rsa_pss_sha384(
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
    let oid = child.signature_algorithm.algorithm.to_id_string();
    verify_tbs_signature(
        &oid,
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
/// Finds the CA certificate in `chain[1..]` whose subject equals `crl.issuer()`, verifies the
/// CRL's signature under that CA's public key, enforces `thisUpdate <= at <= nextUpdate` (refusing
/// missing or expired `nextUpdate`), and refuses if the immediate child certificate's serial
/// appears on the CRL.
pub fn verify_crl_against_chain(
    crl_der: &[u8],
    chain: &[(&'static str, &X509Certificate<'_>)],
    at: ASN1Time,
) -> Result<(), CrlError> {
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
    let oid = crl.signature_algorithm.algorithm.to_id_string();

    // Check every CA in chain[1..] whose subject equals crl.issuer() (not just the first DN hit).
    let mut matched_any = false;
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
                return Err(CrlError::Signature(
                    "CRL issuer KeyUsage does not permit cRLSign".into(),
                ));
            }
            Err(e) => {
                return Err(CrlError::Signature(format!(
                    "malformed CRL issuer KeyUsage extension: {e}"
                )));
            }
            _ => {}
        }
        match verify_tbs_signature(&oid, issuer, tbs, crl.signature_value.data.as_ref()) {
            Ok(()) => {
                matched_any = true;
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
    if !matched_any {
        return match last_sig_err {
            Some(e) => Err(CrlError::Signature(e)),
            None => Err(CrlError::IssuerUnknown),
        };
    }
    Ok(())
}

/// Verify a set of DER CRLs against an already-verified chain, optionally requiring complete
/// revocation coverage for every non-root certificate. With `require_complete`, each issuer in
/// `chain[1..]` must have issued at least one supplied CRL; consequently an ARK/root CRL alone
/// cannot silently leave the VCEK/PCK leaf unchecked. Every supplied CRL is still fully checked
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
    for crl in crls {
        verify_crl_against_chain(crl, chain, at)?;
    }
    if !require_complete {
        return Ok(());
    }

    let mut issuer_names = Vec::with_capacity(crls.len());
    for der in crls {
        let (rest, crl) = CertificateRevocationList::from_der(der)
            .map_err(|e| CrlError::Parse(e.to_string()))?;
        if !rest.is_empty() {
            return Err(CrlError::Parse("trailing bytes after CRL".into()));
        }
        issuer_names.push(crl.issuer().as_raw().to_vec());
    }
    for i in 1..chain.len() {
        let issuer = chain[i].1.subject().as_raw();
        if !issuer_names.iter().any(|name| name.as_slice() == issuer) {
            return Err(CrlError::Missing {
                cert: chain[i - 1].0,
            });
        }
    }
    Ok(())
}
