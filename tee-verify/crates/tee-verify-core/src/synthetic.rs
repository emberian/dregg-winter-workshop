// SPDX-License-Identifier: AGPL-3.0-or-later
//! Synthetic X.509 PKI and hardware-format evidence generators for testing and local dev rigs.
//!
//! Compiled only under `#[cfg(any(test, feature = "insecure-synthetic-pki"))]`. Synthetic evidence
//! proves nothing about hardware: its root of trust is whoever holds the generated `leaf_key`.
//!
//! A verifier that pins a synthetic root in [`crate::TrustAnchors`] runs the same checks on this
//! evidence as on a real quote.

use std::io::Write as _;
use std::path::Path;

use p256::pkcs8::DecodePrivateKey as _;
use rand_core::OsRng;
use rcgen::{
    date_time_ymd, BasicConstraints, CertificateParams, CertificateRevocationListParams,
    CustomExtension, DnType, IsCa, Issuer, KeyIdMethod, KeyPair, KeyUsagePurpose,
    RevokedCertParams, SerialNumber, SignatureAlgorithm, PKCS_ECDSA_P256_SHA256,
    PKCS_ECDSA_P384_SHA384,
};
use sha2::{Digest, Sha256};

use crate::snp::{
    policy_bits, SnpProduct, TcbVersion, CHIP_ID_LEN, MEASUREMENT_LEN, OFF_CHIP_ID,
    OFF_CURRENT_TCB, OFF_GUEST_SVN, OFF_KEY_INFO, OFF_MEASUREMENT, OFF_POLICY, OFF_REPORTED_TCB,
    OFF_REPORT_DATA, OFF_SIGNATURE, OFF_SIGNATURE_ALGO, OFF_VERSION, OFF_VMPL, OID_VCEK_BL_SPL,
    OID_VCEK_FMC_SPL, OID_VCEK_HW_ID, OID_VCEK_SNP_SPL, OID_VCEK_TEE_SPL, OID_VCEK_UCODE_SPL,
    P384_SCALAR_LEN, REPORT_DATA_LEN, REPORT_LEN, SIG_ALGO_ECDSA_P384_SHA384, SIG_COMPONENT_LEN,
};
use crate::tdx::{
    CERT_TYPE_PCK_CHAIN, CERT_TYPE_QE_REPORT, QE_REPORT_LEN, QE_REPORT_OFF_REPORTDATA,
    QE_REPORT_OFF_ISVPRODID, QE_REPORT_OFF_MRSIGNER, TDX_BODY_LEN, TDX_BODY_OFF_MRSEAM,
    TDX_BODY_OFF_MRTD, TDX_BODY_OFF_REPORTDATA, TDX_BODY_OFF_TD_ATTRIBUTES, TDX_HEADER_LEN, TDX_SIGNED_LEN, TD_QE_ISVPRODID, TD_QE_MRSIGNER,
    TEE_TYPE_TDX,
};
use crate::types::{Evidence, TeeVendor};
use crate::x509_chain::parse_cert;

/// Default serial numbers used on synthetic SNP intermediate/leaf certificates for CRL testing.
pub const SYNTH_ASK_SERIAL: u64 = 0x0A51;
pub const SYNTH_VCEK_SERIAL: u64 = 0x0FCE;

/// Default TCB endorsed on synthetic SNP VCEK certificates built by [`vendor_pki`].
pub const DEFAULT_SYNTH_SNP_TCB: TcbVersion = TcbVersion {
    fmc: 0,
    bootloader: 3,
    tee: 1,
    snp: 8,
    microcode: 72,
};

/// Default non-zero chip `hwID` endorsed on synthetic SNP VCEK certificates built by [`vendor_pki`].
pub fn default_synth_chip_id() -> [u8; CHIP_ID_LEN] {
    let mut c = [0u8; CHIP_ID_LEN];
    for (i, b) in c.iter_mut().enumerate() {
        *b = 0x21u8.wrapping_add(i as u8);
    }
    c
}

/// A `root -> int -> leaf` X.509 certificate chain (DER) plus the leaf's PKCS#8 private key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pki {
    pub root: Vec<u8>,
    pub int: Vec<u8>,
    pub leaf: Vec<u8>,
    pub leaf_key: Vec<u8>,
}

pub const PKI_ROOT: &str = "root.der";
pub const PKI_INT: &str = "int.der";
pub const PKI_LEAF: &str = "leaf.der";
pub const PKI_LEAF_KEY: &str = "leaf_key.pkcs8";

impl Pki {
    /// Write the chain and leaf private key to `dir`.
    pub fn write_dir(&self, dir: &Path) -> std::io::Result<()> {
        std::fs::create_dir_all(dir)?;
        for (name, der) in [
            (PKI_ROOT, &self.root),
            (PKI_INT, &self.int),
            (PKI_LEAF, &self.leaf),
            (PKI_LEAF_KEY, &self.leaf_key),
        ] {
            std::fs::File::create(dir.join(name))?.write_all(der)?;
        }
        Ok(())
    }

    /// Read a chain written by [`Pki::write_dir`], validating that every certificate parses.
    pub fn read_dir(dir: &Path) -> Result<Self, String> {
        let read = |name: &str| {
            std::fs::read(dir.join(name))
                .map_err(|e| format!("{}: {e}", dir.join(name).display()))
        };
        let pki = Self {
            root: read(PKI_ROOT)?,
            int: read(PKI_INT)?,
            leaf: read(PKI_LEAF)?,
            leaf_key: read(PKI_LEAF_KEY)?,
        };
        for (name, der) in [
            (PKI_ROOT, &pki.root),
            (PKI_INT, &pki.int),
            (PKI_LEAF, &pki.leaf),
        ] {
            parse_cert(der).map_err(|e| format!("{name}: {e}"))?;
        }
        Ok(pki)
    }

    /// SHA-256 of the root certificate DER.
    pub fn root_digest(&self) -> [u8; 32] {
        Sha256::digest(&self.root).into()
    }
}

fn ca_params(cn: &str, serial: Option<u64>) -> CertificateParams {
    let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
    p.distinguished_name.push(DnType::CommonName, cn);
    p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    p.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    p.serial_number = serial.map(SerialNumber::from);
    p
}

fn arcs(oid: &str) -> Vec<u64> {
    oid.split('.').map(|a| a.parse().unwrap()).collect()
}

fn spl_der(v: u8) -> Vec<u8> {
    if v < 0x80 {
        vec![0x02, 0x01, v]
    } else {
        vec![0x02, 0x02, 0x00, v]
    }
}

fn build_vcek_extensions(
    product: SnpProduct,
    tcb: TcbVersion,
    hw_id: [u8; CHIP_ID_LEN],
    omit: Option<&'static str>,
) -> Vec<CustomExtension> {
    let mut hw = vec![0x04, 0x40];
    hw.extend_from_slice(&hw_id);
    let mut all = vec![
        (OID_VCEK_BL_SPL, spl_der(tcb.bootloader)),
        (OID_VCEK_TEE_SPL, spl_der(tcb.tee)),
        (OID_VCEK_SNP_SPL, spl_der(tcb.snp)),
        (OID_VCEK_UCODE_SPL, spl_der(tcb.microcode)),
        (OID_VCEK_HW_ID, hw),
    ];
    if product.has_fmc() {
        all.push((OID_VCEK_FMC_SPL, spl_der(tcb.fmc)));
    }
    all.into_iter()
        .filter(|(o, _)| Some(*o) != omit)
        .map(|(o, c)| CustomExtension::from_oid_content(&arcs(o), c))
        .collect()
}

/// Generate a fresh `root -> int -> leaf` X.509 PKI with `alg`.
pub fn pki(alg: &'static SignatureAlgorithm, tag: &str, leaf_expired: bool) -> Pki {
    let (rk, ik, lk) = (
        KeyPair::generate_for(alg).unwrap(),
        KeyPair::generate_for(alg).unwrap(),
        KeyPair::generate_for(alg).unwrap(),
    );
    let rp = ca_params(&format!("{tag} root"), None);
    let root = rp.self_signed(&rk).unwrap();
    let ip = ca_params(&format!("{tag} int"), Some(SYNTH_ASK_SERIAL));
    let int = ip
        .signed_by(&ik, &Issuer::from_params(&rp, &rk))
        .unwrap();
    let mut lp = CertificateParams::new(Vec::<String>::new()).unwrap();
    lp.distinguished_name
        .push(DnType::CommonName, format!("{tag} leaf"));
    lp.serial_number = Some(SerialNumber::from(SYNTH_VCEK_SERIAL));
    if leaf_expired {
        lp.not_after = date_time_ymd(2000, 1, 1);
    }
    let leaf = lp
        .signed_by(&lk, &Issuer::from_params(&ip, &ik))
        .unwrap();
    Pki {
        root: root.der().to_vec(),
        int: int.der().to_vec(),
        leaf: leaf.der().to_vec(),
        leaf_key: lk.serialized_der().to_vec(),
    }
}

/// Full synthetic SNP PKI bundle retaining CA signing keys so tests can issue real signed CRLs.
pub struct SnpPkiBundle {
    pub product: SnpProduct,
    pub pki: Pki,
    pub tcb: TcbVersion,
    pub hw_id: [u8; CHIP_ID_LEN],
    ark_key: KeyPair,
    ark_params: CertificateParams,
    ask_key: KeyPair,
    ask_params: CertificateParams,
}

impl SnpPkiBundle {
    /// Sign a DER CRL issued by the synthetic ARK.
    pub fn ark_crl(&self, revoked_serials: &[u64], next_update_year: i32) -> Vec<u8> {
        sign_crl(&self.ark_params, &self.ark_key, revoked_serials, next_update_year)
    }

    /// Sign a DER CRL issued by the synthetic ASK.
    pub fn ask_crl(&self, revoked_serials: &[u64], next_update_year: i32) -> Vec<u8> {
        sign_crl(&self.ask_params, &self.ask_key, revoked_serials, next_update_year)
    }

    /// A CRL carrying the genuine ARK issuer name but signed by a fresh, wrong key.
    pub fn forged_ark_crl(&self, revoked_serials: &[u64], next_update_year: i32) -> Vec<u8> {
        let wrong_key = KeyPair::generate_for(&PKCS_ECDSA_P384_SHA384).unwrap();
        sign_crl(&self.ark_params, &wrong_key, revoked_serials, next_update_year)
    }
}

/// Sign a DER X.509 CRL under `issuer_params` / `issuer_key`.
pub fn sign_crl(
    issuer_params: &CertificateParams,
    issuer_key: &KeyPair,
    revoked: &[u64],
    next_update_year: i32,
) -> Vec<u8> {
    let params = CertificateRevocationListParams {
        this_update: date_time_ymd(2020, 1, 1),
        next_update: date_time_ymd(next_update_year, 1, 1),
        crl_number: SerialNumber::from(1u64),
        issuing_distribution_point: None,
        revoked_certs: revoked
            .iter()
            .map(|&s| RevokedCertParams {
                serial_number: SerialNumber::from(s),
                revocation_time: date_time_ymd(2021, 1, 1),
                reason_code: None,
                invalidity_date: None,
            })
            .collect(),
        key_identifier_method: KeyIdMethod::Sha256,
    };
    params
        .signed_by(&Issuer::from_params(issuer_params, issuer_key))
        .expect("CRL sign")
        .der()
        .to_vec()
}

/// Build an `ARK -> ASK -> VCEK` ECDSA P-384 chain whose VCEK carries real AMD VCEK X.509
/// extensions (`blSPL`, `teeSPL`, `snpSPL`, `ucodeSPL`, optional Turin `fmcSPL`, and `hwID`).
pub fn build_snp_pki_bundle(
    product: SnpProduct,
    tcb: TcbVersion,
    hw_id: [u8; CHIP_ID_LEN],
    omit_oid: Option<&'static str>,
    leaf_expired: bool,
) -> SnpPkiBundle {
    let ark_key = KeyPair::generate_for(&PKCS_ECDSA_P384_SHA384).unwrap();
    let ark_params = ca_params("ARK-synth", None);
    let ark_cert = ark_params.self_signed(&ark_key).unwrap();

    let ask_key = KeyPair::generate_for(&PKCS_ECDSA_P384_SHA384).unwrap();
    let ask_params = ca_params("ASK-synth", Some(SYNTH_ASK_SERIAL));
    let ask_cert = ask_params
        .signed_by(&ask_key, &Issuer::from_params(&ark_params, &ark_key))
        .unwrap();

    let vcek_key = KeyPair::generate_for(&PKCS_ECDSA_P384_SHA384).unwrap();
    let mut vcek_params = CertificateParams::new(Vec::<String>::new()).unwrap();
    vcek_params
        .distinguished_name
        .push(DnType::CommonName, "VCEK-synth");
    vcek_params.serial_number = Some(SerialNumber::from(SYNTH_VCEK_SERIAL));
    if leaf_expired {
        vcek_params.not_after = date_time_ymd(2000, 1, 1);
    }
    vcek_params.custom_extensions = build_vcek_extensions(product, tcb, hw_id, omit_oid);
    let vcek_cert = vcek_params
        .signed_by(&vcek_key, &Issuer::from_params(&ask_params, &ask_key))
        .unwrap();

    SnpPkiBundle {
        product,
        pki: Pki {
            root: ark_cert.der().to_vec(),
            int: ask_cert.der().to_vec(),
            leaf: vcek_cert.der().to_vec(),
            leaf_key: vcek_key.serialized_der().to_vec(),
        },
        tcb,
        hw_id,
        ark_key,
        ark_params,
        ask_key,
        ask_params,
    }
}

/// Generate a fresh ephemeral `root -> int -> leaf` PKI for `vendor` using OS entropy:
/// - AWS Nitro: ECDSA P-384
/// - AMD SEV-SNP: ECDSA P-384 with AMD VCEK TCB & hwID extensions
/// - Intel TDX: ECDSA P-256
pub fn vendor_pki(vendor: TeeVendor, tag: &str) -> Pki {
    match vendor {
        TeeVendor::AwsNitro => pki(&PKCS_ECDSA_P384_SHA384, tag, false),
        TeeVendor::AmdSevSnp => build_snp_pki_bundle(
            SnpProduct::Milan,
            DEFAULT_SYNTH_SNP_TCB,
            default_synth_chip_id(),
            None,
            false,
        )
        .pki,
        TeeVendor::IntelTdx => pki(&PKCS_ECDSA_P256_SHA256, tag, false),
    }
}

/// Validate that `leaf_key` is a PKCS#8 private key on `vendor`'s curve.
pub fn check_key(vendor: TeeVendor, leaf_key: &[u8]) -> Result<(), String> {
    match vendor {
        TeeVendor::AwsNitro | TeeVendor::AmdSevSnp => {
            p384::ecdsa::SigningKey::from_pkcs8_der(leaf_key)
                .map(|_| ())
                .map_err(|e| format!("leaf key is not a P-384 PKCS#8 key: {e}"))
        }
        TeeVendor::IntelTdx => p256::ecdsa::SigningKey::from_pkcs8_der(leaf_key)
            .map(|_| ())
            .map_err(|e| format!("leaf key is not a P-256 PKCS#8 key: {e}")),
    }
}

fn p384_signer(k: &[u8]) -> p384::ecdsa::SigningKey {
    p384::ecdsa::SigningKey::from_pkcs8_der(k).expect("P-384 PKCS#8 key")
}

/// Mutable field set for constructing synthetic SEV-SNP reports.
#[derive(Clone, Debug)]
pub struct SnpFields {
    pub version: u32,
    pub guest_svn: u32,
    pub policy: u64,
    pub vmpl: u32,
    pub sig_algo: u32,
    pub key_info: u32,
    pub reported_tcb: TcbVersion,
    /// `CURRENT_TCB`; `None` writes `reported_tcb`.
    pub current_tcb: Option<TcbVersion>,
    pub chip_id: [u8; CHIP_ID_LEN],
    pub measurement: [u8; MEASUREMENT_LEN],
    pub report_data: [u8; REPORT_DATA_LEN],
}

/// Construct and sign a 1184-byte synthetic SEV-SNP report from `f` under `product`'s TCB layout.
pub fn snp_report_from_fields(p: &Pki, f: &SnpFields, product: SnpProduct) -> Vec<u8> {
    use p384::ecdsa::signature::Signer;

    let mut r = vec![0u8; REPORT_LEN];
    r[OFF_VERSION..OFF_VERSION + 4].copy_from_slice(&f.version.to_le_bytes());
    r[OFF_GUEST_SVN..OFF_GUEST_SVN + 4].copy_from_slice(&f.guest_svn.to_le_bytes());
    r[OFF_POLICY..OFF_POLICY + 8].copy_from_slice(&f.policy.to_le_bytes());
    r[OFF_VMPL..OFF_VMPL + 4].copy_from_slice(&f.vmpl.to_le_bytes());
    r[OFF_SIGNATURE_ALGO..OFF_SIGNATURE_ALGO + 4].copy_from_slice(&f.sig_algo.to_le_bytes());
    r[OFF_KEY_INFO..OFF_KEY_INFO + 4].copy_from_slice(&f.key_info.to_le_bytes());
    let tcb = f.reported_tcb.to_report_bytes(product);
    let current = f.current_tcb.unwrap_or(f.reported_tcb).to_report_bytes(product);
    r[OFF_CURRENT_TCB..OFF_CURRENT_TCB + 8].copy_from_slice(&current);
    r[OFF_REPORTED_TCB..OFF_REPORTED_TCB + 8].copy_from_slice(&tcb);
    r[OFF_REPORT_DATA..OFF_REPORT_DATA + REPORT_DATA_LEN].copy_from_slice(&f.report_data);
    r[OFF_MEASUREMENT..OFF_MEASUREMENT + MEASUREMENT_LEN].copy_from_slice(&f.measurement);
    r[OFF_CHIP_ID..OFF_CHIP_ID + CHIP_ID_LEN].copy_from_slice(&f.chip_id);

    let sig: p384::ecdsa::Signature = p384_signer(&p.leaf_key).sign(&r[..OFF_SIGNATURE]);
    let be = sig.to_bytes();
    for i in 0..P384_SCALAR_LEN {
        r[OFF_SIGNATURE + i] = be[P384_SCALAR_LEN - 1 - i];
        r[OFF_SIGNATURE + SIG_COMPONENT_LEN + i] = be[2 * P384_SCALAR_LEN - 1 - i];
    }
    r
}

/// Construct and sign a well-formed synthetic SEV-SNP report matching `vendor_pki(AmdSevSnp, _)`'s
/// VCEK extensions (`DEFAULT_SYNTH_SNP_TCB`, `default_synth_chip_id()`).
pub fn snp_report(
    p: &Pki,
    measurement: [u8; 48],
    report_data: [u8; 64],
    version: u32,
) -> Vec<u8> {
    let f = SnpFields {
        version,
        guest_svn: 0,
        policy: policy_bits::RESERVED_MBO,
        vmpl: 0,
        sig_algo: SIG_ALGO_ECDSA_P384_SHA384,
        key_info: 0,
        reported_tcb: DEFAULT_SYNTH_SNP_TCB,
        current_tcb: None,
        chip_id: default_synth_chip_id(),
        measurement,
        report_data,
    };
    snp_report_from_fields(p, &f, SnpProduct::Milan)
}

/// Construct and sign a synthetic AWS Nitro CBOR `COSE_Sign1` (ES384) attestation document with
/// optional `user_data`, `nonce`, and `public_key`.
#[allow(clippy::too_many_arguments)]
pub fn nitro_doc_full(
    p: &Pki,
    pcr0: [u8; 48],
    pcr1: [u8; 48],
    pcr2: [u8; 48],
    user_data: Option<&[u8]>,
    nonce: Option<&[u8]>,
    public_key: Option<&[u8]>,
    ts_ms: u64,
    cabundle: &[&[u8]],
) -> Vec<u8> {
    use ciborium::value::Value as V;
    use p384::ecdsa::signature::Signer;

    let bytes = |b: &[u8]| V::Bytes(b.to_vec());
    let mut entries = vec![
        (V::Text("module_id".into()), V::Text("i-synth-enc0".into())),
        (V::Text("digest".into()), V::Text("SHA384".into())),
        (V::Text("timestamp".into()), V::Integer(ts_ms.into())),
        (
            V::Text("pcrs".into()),
            V::Map(vec![
                (V::Integer(0u8.into()), bytes(&pcr0)),
                (V::Integer(1u8.into()), bytes(&pcr1)),
                (V::Integer(2u8.into()), bytes(&pcr2)),
            ]),
        ),
        (V::Text("certificate".into()), bytes(&p.leaf)),
        (
            V::Text("cabundle".into()),
            V::Array(cabundle.iter().map(|c| bytes(c)).collect()),
        ),
    ];
    if let Some(ud) = user_data {
        entries.push((V::Text("user_data".into()), bytes(ud)));
    }
    if let Some(n) = nonce {
        entries.push((V::Text("nonce".into()), bytes(n)));
    }
    if let Some(pk) = public_key {
        entries.push((V::Text("public_key".into()), bytes(pk)));
    }

    let mut payload = Vec::new();
    ciborium::into_writer(&V::Map(entries), &mut payload).unwrap();
    let mut protected = Vec::new();
    ciborium::into_writer(
        &V::Map(vec![(V::Integer(1.into()), V::Integer((-35i64).into()))]),
        &mut protected,
    )
    .unwrap();
    let mut signed = Vec::new();
    ciborium::into_writer(
        &V::Array(vec![
            V::Text("Signature1".into()),
            bytes(&protected),
            bytes(&[]),
            bytes(&payload),
        ]),
        &mut signed,
    )
    .unwrap();
    let sig: p384::ecdsa::Signature = p384_signer(&p.leaf_key).sign(&signed);
    let mut out = Vec::new();
    ciborium::into_writer(
        &V::Array(vec![
            bytes(&protected),
            V::Map(vec![]),
            bytes(&payload),
            bytes(&sig.to_bytes()),
        ]),
        &mut out,
    )
    .unwrap();
    out
}

/// Convenience builder for a synthetic AWS Nitro attestation document carrying `user_data`.
pub fn nitro_doc(
    p: &Pki,
    pcr0: [u8; 48],
    user_data: &[u8],
    ts_ms: u64,
    cabundle: &[&[u8]],
) -> Vec<u8> {
    nitro_doc_full(
        p,
        pcr0,
        [1u8; 48],
        [2u8; 48],
        Some(user_data),
        None,
        None,
        ts_ms,
        cabundle,
    )
}

/// Construct and sign a synthetic Intel TDX DCAP v4 quote using a fresh ephemeral
/// ECDSA P-256 attestation key (from OS entropy), bound in a QE report signed by `pck`'s leaf key.
pub fn tdx_quote(pck: &Pki, mrtd: [u8; 48], report_data: [u8; 64]) -> Vec<u8> {
    tdx_quote_with(pck, mrtd, report_data, |_| {})
}

/// [`tdx_quote`] with `edit` applied to the 584-byte TD report body before the attestation key
/// signs it. The body starts as a production TD under an Intel-signed TDX module: a non-zero
/// `MRSEAM`, zero `MRSIGNERSEAM` and `SEAMATTRIBUTES`, and `TD_ATTRIBUTES` with only
/// `SEPT_VE_DISABLE` set.
pub fn tdx_quote_with(
    pck: &Pki,
    mrtd: [u8; 48],
    report_data: [u8; 64],
    edit: impl FnOnce(&mut [u8]),
) -> Vec<u8> {
    use p256::ecdsa::signature::Signer;

    let mut q = vec![0u8; TDX_SIGNED_LEN];
    q[0..2].copy_from_slice(&4u16.to_le_bytes());
    q[2..4].copy_from_slice(&2u16.to_le_bytes());
    q[4..8].copy_from_slice(&TEE_TYPE_TDX.to_le_bytes());
    q[12..28].copy_from_slice(&crate::tdx::INTEL_QE_VENDOR);
    let b = TDX_HEADER_LEN;
    q[b + TDX_BODY_OFF_MRSEAM..b + TDX_BODY_OFF_MRSEAM + 48].copy_from_slice(&[0x5Eu8; 48]);
    // Bit 28, SEPT_VE_DISABLE.
    q[b + TDX_BODY_OFF_TD_ATTRIBUTES + 3] = 0x10;
    q[b + TDX_BODY_OFF_MRTD..b + TDX_BODY_OFF_MRTD + 48].copy_from_slice(&mrtd);
    q[b + TDX_BODY_OFF_REPORTDATA..b + TDX_BODY_OFF_REPORTDATA + 64].copy_from_slice(&report_data);
    edit(&mut q[b..b + TDX_BODY_LEN]);

    // Ephemeral per-quote P-256 attestation key from OS RNG.
    let ak = p256::ecdsa::SigningKey::random(&mut OsRng);
    let ak_pub = ak.verifying_key().to_encoded_point(false);
    let ak_xy = &ak_pub.as_bytes()[1..];

    let auth = b"qe-auth".to_vec();
    let mut qe = vec![0u8; QE_REPORT_LEN];
    qe[QE_REPORT_OFF_MRSIGNER..QE_REPORT_OFF_MRSIGNER + 32].copy_from_slice(&TD_QE_MRSIGNER);
    qe[QE_REPORT_OFF_ISVPRODID..QE_REPORT_OFF_ISVPRODID + 2]
        .copy_from_slice(&TD_QE_ISVPRODID.to_le_bytes());
    let mut h = Sha256::new();
    h.update(ak_xy);
    h.update(&auth);
    qe[QE_REPORT_OFF_REPORTDATA..QE_REPORT_OFF_REPORTDATA + 32].copy_from_slice(&h.finalize());

    let pck_key = p256::ecdsa::SigningKey::from_pkcs8_der(&pck.leaf_key).unwrap();
    let qe_sig: p256::ecdsa::Signature = pck_key.sign(&qe);
    let quote_sig: p256::ecdsa::Signature = ak.sign(&q);

    let pem_cert = |der: &[u8]| ::pem::encode(&::pem::Pem::new("CERTIFICATE", der.to_vec()));
    let chain = format!(
        "{}{}{}",
        pem_cert(&pck.leaf),
        pem_cert(&pck.int),
        pem_cert(&pck.root)
    );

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

/// What [`crate::VerifiedAttestation::measurement`] is of [`evidence`] made over `measurement`: its trust domain
/// has booted nothing after the firmware.
pub fn measured(vendor: TeeVendor, measurement: [u8; 48]) -> [u8; 48] {
    match vendor {
        TeeVendor::IntelTdx => crate::fold_tdx_measurement(&measurement, &[0; 48], &[0; 48], &[0; 48]),
        TeeVendor::AmdSevSnp | TeeVendor::AwsNitro => measurement,
    }
}

/// Build `vendor`'s native evidence structure over `measurement` and `report_data`, signed by
/// `pki`'s leaf key and dated `now_unix`.
pub fn evidence(
    vendor: TeeVendor,
    pki: &Pki,
    measurement: [u8; 48],
    report_data: [u8; 64],
    now_unix: i64,
) -> Result<Evidence, String> {
    check_key(vendor, &pki.leaf_key)?;
    Ok(match vendor {
        TeeVendor::AwsNitro => Evidence::Nitro(nitro_doc(
            pki,
            measurement,
            &report_data,
            now_unix as u64 * 1000,
            &[&pki.root, &pki.int],
        )),
        TeeVendor::AmdSevSnp => Evidence::SevSnp {
            report: snp_report(pki, measurement, report_data, 4),
            vcek: pki.leaf.clone(),
            ask: pki.int.clone(),
            ark: pki.root.clone(),
        },
        TeeVendor::IntelTdx => Evidence::Tdx(tdx_quote(pki, measurement, report_data)),
    })
}
