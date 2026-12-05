//! Rival-silicon attestation triad: AMD SEV-SNP, Intel TDX and AWS Nitro evidence, each parsed in its
//! vendor wire format, checked against a pinned key, and reduced to a [`QuoteEnvelope`]
//! `(vendor, measurement_sha384, shard_pubkey, nonce)`. [`TriadPolicy::verify_triad`] demands exactly one
//! enclave from each of the three vendors (`distinct_vendors == 3`), each running a pinned binary, all bound
//! to one session nonce, with distinct ephemeral shard keys. [`TriadSeed::provision`] then turns an accepted
//! triad into the condenser seed, built from one contribution per enclave.
//!
//! ## What is verified
//! * **Report layout.** Nitro: a CBOR `COSE_Sign1` whose protected header is exactly `{1: -35}` (ES384),
//!   whose payload is the attestation document map (`pcrs`, `user_data`, `certificate`, `cabundle`, ...),
//!   signed over the RFC 9052 `Sig_structure`. SNP: the 1184-byte `ATTESTATION_REPORT` (version 2..=5,
//!   signature algorithm 1 = ECDSA-P384-SHA384, `report_data` at `0x50`, `measurement` at `0x90`, `r || s` as
//!   72-byte little-endian integers at `0x2A0`, signed bytes `0..0x2A0`). TDX: a version-4 DCAP quote
//!   (48-byte header with attestation key type 2 and TEE type `0x81`, 584-byte TD report body with `MRTD`
//!   at body offset 136 and `REPORTDATA` at 520, an ECDSA-P256 signature and attestation public key).
//!   Truncated or oddly sized evidence is rejected.
//! * **Signature under a pinned key.** SNP under one of the pinned VCEK keys (P-384), TDX under one of the
//!   pinned attestation keys (P-256), Nitro under a chain that must start at the pinned root key (P-384).
//! * **Measurement.** The SHA-384 measurement (SNP `MEASUREMENT`, TDX `MRTD`, Nitro `PCR0`) must be in the
//!   per-vendor allow-list of verified-binary digests.
//! * **Nonce binding.** `report_data` / `user_data` must equal [`report_data_binding`] of the session nonce
//!   and the enclave's shard key, so evidence for another session or another key is rejected, and a
//!   [`NonceLedger`] refuses to provision twice for the same nonce.
//!
//! ## What is not verified
//! The vendors' certificate chains are not walked here. SNP: no ARK/ASK RSA-PSS walk to the VCEK (the VCEK
//! set is pinned directly). TDX: no QE report / PCK chain to the Intel root and no TCB collateral (the
//! attestation key is pinned directly). Nitro: the `cabundle` is a minimal chain of `pubkey || parent
//! signature` links ending at a pinned root key, not DER X.509. Whoever deploys this pins the keys obtained
//! from AMD KDS, Intel PCS and the AWS Nitro root; TCB version, debug policy and certificate revocation are
//! outside this module. The [`fixtures`] sign synthetic evidence under locally generated test keys: they
//! exercise the parsers and the accept/reject rules, nothing about real silicon.

use dragons_breath_core::field::{fadd, Mat, Xof};
use p384::ecdsa::signature::Verifier as _;
use sha2::{Digest, Sha256, Sha384};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Vendor {
    AmdSevSnp,
    IntelTdx,
    AwsNitro,
}

#[derive(Debug, PartialEq, Eq)]
pub enum TriadError {
    Parse(&'static str),
    BadSignature(Vendor),
    UnpinnedRoot(Vendor),
    UnpinnedMeasurement(Vendor),
    ReportDataMismatch(Vendor),
    DuplicateShardKey,
    VendorCount { have: usize, need: usize },
    ReplayedNonce,
}

impl std::fmt::Display for TriadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for TriadError {}

/// A vendor-neutral, verified quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuoteEnvelope {
    pub vendor: Vendor,
    pub measurement_sha384: [u8; 48],
    pub shard_pubkey: [u8; 32],
    pub nonce: [u8; 32],
}

/// The 64 bytes every vendor's user-data slot must carry: a SHA-512 binding of the session nonce and the
/// enclave's ephemeral shard key.
pub fn report_data_binding(nonce: &[u8; 32], shard_pubkey: &[u8; 32]) -> [u8; 64] {
    let mut h = sha2::Sha512::new();
    h.update(b"DRAGONSBREATH/TRIAD/REPORTDATA/v1");
    h.update(nonce);
    h.update(shard_pubkey);
    h.finalize().into()
}

pub fn sha384(bytes: &[u8]) -> [u8; 48] {
    Sha384::digest(bytes).into()
}

// ---------------------------------------------------------------------------------------------
// Minimal CBOR (definite lengths; majors 0..6, tags skipped)
// ---------------------------------------------------------------------------------------------


#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cbor {
    Uint(u64),
    Neg(i64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Cbor>),
    Map(Vec<(Cbor, Cbor)>),
}

fn put_head(out: &mut Vec<u8>, major: u8, v: u64) {
    let m = major << 5;
    if v < 24 {
        out.push(m | v as u8);
    } else if v <= 0xff {
        out.push(m | 24);
        out.push(v as u8);
    } else if v <= 0xffff {
        out.push(m | 25);
        out.extend_from_slice(&(v as u16).to_be_bytes());
    } else if v <= 0xffff_ffff {
        out.push(m | 26);
        out.extend_from_slice(&(v as u32).to_be_bytes());
    } else {
        out.push(m | 27);
        out.extend_from_slice(&v.to_be_bytes());
    }
}

impl Cbor {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Cbor::Uint(v) => put_head(out, 0, *v),
            Cbor::Neg(v) => put_head(out, 1, (-1 - *v) as u64),
            Cbor::Bytes(b) => {
                put_head(out, 2, b.len() as u64);
                out.extend_from_slice(b);
            }
            Cbor::Text(t) => {
                put_head(out, 3, t.len() as u64);
                out.extend_from_slice(t.as_bytes());
            }
            Cbor::Array(a) => {
                put_head(out, 4, a.len() as u64);
                a.iter().for_each(|x| x.encode(out));
            }
            Cbor::Map(m) => {
                put_head(out, 5, m.len() as u64);
                for (k, v) in m {
                    k.encode(out);
                    v.encode(out);
                }
            }
        }
    }
    pub fn to_vec(&self) -> Vec<u8> {
        let mut v = Vec::new();
        self.encode(&mut v);
        v
    }

    fn decode_at(b: &[u8], pos: &mut usize, depth: u8) -> Result<Cbor, TriadError> {
        if depth > 8 {
            return Err(TriadError::Parse("cbor depth"));
        }
        let head = *b.get(*pos).ok_or(TriadError::Parse("cbor eof"))?;
        *pos += 1;
        let (major, info) = (head >> 5, head & 31);
        let val: u64 = match info {
            0..=23 => info as u64,
            24..=27 => {
                let n = 1usize << (info - 24);
                let s = b.get(*pos..*pos + n).ok_or(TriadError::Parse("cbor eof"))?;
                *pos += n;
                s.iter().fold(0u64, |a, &x| (a << 8) | x as u64)
            }
            _ => return Err(TriadError::Parse("cbor indefinite/unsupported")),
        };
        let take = |pos: &mut usize, n: u64| -> Result<&[u8], TriadError> {
            let n = usize::try_from(n).map_err(|_| TriadError::Parse("cbor len"))?;
            let s = b.get(*pos..pos.checked_add(n).ok_or(TriadError::Parse("cbor len"))?);
            let s = s.ok_or(TriadError::Parse("cbor eof"))?;
            *pos += n;
            Ok(s)
        };
        Ok(match major {
            0 => Cbor::Uint(val),
            1 => Cbor::Neg(-1 - i64::try_from(val).map_err(|_| TriadError::Parse("neg range"))?),
            2 => Cbor::Bytes(take(pos, val)?.to_vec()),
            3 => Cbor::Text(
                String::from_utf8(take(pos, val)?.to_vec()).map_err(|_| TriadError::Parse("utf8"))?,
            ),
            4 => {
                if val > 4096 {
                    return Err(TriadError::Parse("cbor array too long"));
                }
                let mut v = Vec::new();
                for _ in 0..val {
                    v.push(Cbor::decode_at(b, pos, depth + 1)?);
                }
                Cbor::Array(v)
            }
            5 => {
                if val > 4096 {
                    return Err(TriadError::Parse("cbor map too long"));
                }
                let mut v = Vec::new();
                for _ in 0..val {
                    let k = Cbor::decode_at(b, pos, depth + 1)?;
                    let x = Cbor::decode_at(b, pos, depth + 1)?;
                    v.push((k, x));
                }
                Cbor::Map(v)
            }
            6 => Cbor::decode_at(b, pos, depth + 1)?, // tag: Nitro docs may carry tag 18
            _ => return Err(TriadError::Parse("cbor major")),
        })
    }
    pub fn decode(b: &[u8]) -> Result<Cbor, TriadError> {
        let mut pos = 0;
        let v = Cbor::decode_at(b, &mut pos, 0)?;
        if pos != b.len() {
            return Err(TriadError::Parse("cbor trailing bytes"));
        }
        Ok(v)
    }
    fn map_get(&self, key: &str) -> Option<&Cbor> {
        match self {
            Cbor::Map(m) => m.iter().find(|(k, _)| matches!(k, Cbor::Text(t) if t == key)).map(|(_, v)| v),
            _ => None,
        }
    }
    fn bytes(&self) -> Option<&[u8]> {
        match self {
            Cbor::Bytes(b) => Some(b),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// AWS Nitro: COSE_Sign1 / ES384
// ---------------------------------------------------------------------------------------------

const CHAIN_DOMAIN: &[u8] = b"DRAGONSBREATH/TRIAD/CHAINLINK/v1";

/// RFC 9052 `Sig_structure` for `COSE_Sign1`.
fn cose_sig_structure(protected: &[u8], payload: &[u8]) -> Vec<u8> {
    Cbor::Array(vec![
        Cbor::Text("Signature1".into()),
        Cbor::Bytes(protected.to_vec()),
        Cbor::Bytes(vec![]),
        Cbor::Bytes(payload.to_vec()),
    ])
    .to_vec()
}

fn p384_verify(pubkey_sec1: &[u8], msg: &[u8], sig_rs: &[u8]) -> bool {
    let Ok(vk) = p384::ecdsa::VerifyingKey::from_sec1_bytes(pubkey_sec1) else { return false };
    let Ok(sig) = p384::ecdsa::Signature::from_slice(sig_rs) else { return false };
    vk.verify(msg, &sig).is_ok()
}

fn p256_verify(pubkey_sec1: &[u8], msg: &[u8], sig_rs: &[u8]) -> bool {
    use p256::ecdsa::signature::Verifier as _;
    let Ok(vk) = p256::ecdsa::VerifyingKey::from_sec1_bytes(pubkey_sec1) else { return false };
    let Ok(sig) = p256::ecdsa::Signature::from_slice(sig_rs) else { return false };
    vk.verify(msg, &sig).is_ok()
}

/// Everything an adapter extracts from a verified piece of evidence.
struct Claims {
    measurement: [u8; 48],
    report_data: [u8; 64],
}

fn verify_nitro(doc: &[u8], root_pubkey: &[u8]) -> Result<Claims, TriadError> {
    let cose = Cbor::decode(doc)?;
    let Cbor::Array(parts) = cose else { return Err(TriadError::Parse("COSE_Sign1 not an array")) };
    let [Cbor::Bytes(protected), _unprot, Cbor::Bytes(payload), Cbor::Bytes(sig)] = parts.as_slice() else {
        return Err(TriadError::Parse("COSE_Sign1 shape"));
    };
    // protected header must be exactly {1: -35}: alg = ES384.
    if Cbor::decode(protected)? != Cbor::Map(vec![(Cbor::Uint(1), Cbor::Neg(-35))]) {
        return Err(TriadError::Parse("COSE alg is not ES384"));
    }
    if sig.len() != 96 {
        return Err(TriadError::Parse("ES384 signature must be 96 bytes"));
    }
    let pd = Cbor::decode(payload)?;
    let leaf = pd.map_get("certificate").and_then(Cbor::bytes).ok_or(TriadError::Parse("certificate"))?;
    let Some(Cbor::Array(bundle)) = pd.map_get("cabundle") else { return Err(TriadError::Parse("cabundle")) };
    // Chain: cabundle[0] is the root and must be the pinned root; every later link, then the leaf, is
    // `pubkey(97) || sig(96)` signed by the previous key over `CHAIN_DOMAIN || pubkey`.
    let mut cur: Vec<u8> = match bundle.first().and_then(Cbor::bytes) {
        Some(r) if r == root_pubkey => r.to_vec(),
        _ => return Err(TriadError::UnpinnedRoot(Vendor::AwsNitro)),
    };
    let links = bundle[1..].iter().map(|c| c.bytes()).chain(std::iter::once(Some(leaf)));
    for l in links {
        let l = l.ok_or(TriadError::Parse("cabundle entry"))?;
        if l.len() != 97 + 96 {
            return Err(TriadError::Parse("chain link length"));
        }
        let mut m = CHAIN_DOMAIN.to_vec();
        m.extend_from_slice(&l[..97]);
        if !p384_verify(&cur, &m, &l[97..]) {
            return Err(TriadError::BadSignature(Vendor::AwsNitro));
        }
        cur = l[..97].to_vec();
    }
    let msg = cose_sig_structure(protected, payload);
    if !p384_verify(&cur, &msg, sig) {
        return Err(TriadError::BadSignature(Vendor::AwsNitro));
    }
    let Some(Cbor::Map(pcrs)) = pd.map_get("pcrs") else { return Err(TriadError::Parse("pcrs")) };
    let pcr0 = pcrs
        .iter()
        .find(|(k, _)| *k == Cbor::Uint(0))
        .and_then(|(_, v)| v.bytes())
        .ok_or(TriadError::Parse("pcr0"))?;
    let measurement: [u8; 48] = pcr0.try_into().map_err(|_| TriadError::Parse("pcr0 must be 48 bytes"))?;
    let ud = pd.map_get("user_data").and_then(Cbor::bytes).ok_or(TriadError::Parse("user_data"))?;
    let report_data: [u8; 64] = ud.try_into().map_err(|_| TriadError::Parse("user_data must be 64 bytes"))?;
    Ok(Claims { measurement, report_data })
}

// ---------------------------------------------------------------------------------------------
// AMD SEV-SNP: 1184-byte ATTESTATION_REPORT
// ---------------------------------------------------------------------------------------------

pub const SNP_REPORT_LEN: usize = 1184;
const SNP_SIGNED_LEN: usize = 0x2A0;

fn le72_to_be48(le: &[u8]) -> Option<[u8; 48]> {
    // 72-byte little-endian integer holding a 384-bit value: the top 24 bytes must be zero.
    if le.len() != 72 || le[48..].iter().any(|&b| b != 0) {
        return None;
    }
    let mut be = [0u8; 48];
    for i in 0..48 {
        be[i] = le[47 - i];
    }
    Some(be)
}

fn verify_snp(report: &[u8], vcek_keys: &BTreeSet<Vec<u8>>) -> Result<Claims, TriadError> {
    if report.len() != SNP_REPORT_LEN {
        return Err(TriadError::Parse("SNP report must be 1184 bytes"));
    }
    let version = u32::from_le_bytes(report[0..4].try_into().unwrap());
    if !(2..=5).contains(&version) {
        return Err(TriadError::Parse("SNP report version"));
    }
    if u32::from_le_bytes(report[0x34..0x38].try_into().unwrap()) != 1 {
        return Err(TriadError::Parse("SNP signature algo is not ECDSA-P384-SHA384"));
    }
    let r = le72_to_be48(&report[0x2A0..0x2A0 + 72]).ok_or(TriadError::Parse("SNP r"))?;
    let s = le72_to_be48(&report[0x2A0 + 72..0x2A0 + 144]).ok_or(TriadError::Parse("SNP s"))?;
    let mut rs = [0u8; 96];
    rs[..48].copy_from_slice(&r);
    rs[48..].copy_from_slice(&s);
    let signed = &report[..SNP_SIGNED_LEN];
    if !vcek_keys.iter().any(|k| p384_verify(k, signed, &rs)) {
        return Err(TriadError::BadSignature(Vendor::AmdSevSnp));
    }
    Ok(Claims {
        measurement: report[0x90..0x90 + 48].try_into().unwrap(),
        report_data: report[0x50..0x50 + 64].try_into().unwrap(),
    })
}

// ---------------------------------------------------------------------------------------------
// Intel TDX: DCAP quote v4
// ---------------------------------------------------------------------------------------------

const TDX_HEADER: usize = 48;
const TDX_BODY: usize = 584;
const TDX_MRTD: usize = TDX_HEADER + 136;
const TDX_REPORTDATA: usize = TDX_HEADER + 520;

fn verify_tdx(quote: &[u8], attestation_keys: &BTreeSet<Vec<u8>>) -> Result<Claims, TriadError> {
    let need = TDX_HEADER + TDX_BODY + 4 + 64 + 64;
    if quote.len() < need {
        return Err(TriadError::Parse("TDX quote too short"));
    }
    if u16::from_le_bytes([quote[0], quote[1]]) != 4
        || u16::from_le_bytes([quote[2], quote[3]]) != 2
        || u32::from_le_bytes(quote[4..8].try_into().unwrap()) != 0x81
    {
        return Err(TriadError::Parse("not a v4 ECDSA-256 TDX quote"));
    }
    let sd = TDX_HEADER + TDX_BODY;
    let sig_len = u32::from_le_bytes(quote[sd..sd + 4].try_into().unwrap()) as usize;
    if sig_len + sd + 4 != quote.len() || sig_len < 128 {
        return Err(TriadError::Parse("TDX signature data length"));
    }
    let sig = &quote[sd + 4..sd + 4 + 64];
    let mut pk = vec![0x04u8];
    pk.extend_from_slice(&quote[sd + 4 + 64..sd + 4 + 128]);
    if !attestation_keys.contains(&pk) || !p256_verify(&pk, &quote[..TDX_HEADER + TDX_BODY], sig) {
        return Err(TriadError::BadSignature(Vendor::IntelTdx));
    }
    Ok(Claims {
        measurement: quote[TDX_MRTD..TDX_MRTD + 48].try_into().unwrap(),
        report_data: quote[TDX_REPORTDATA..TDX_REPORTDATA + 64].try_into().unwrap(),
    })
}

// ---------------------------------------------------------------------------------------------
// Policy and the 3-of-3 rival-vendor triad
// ---------------------------------------------------------------------------------------------

/// Raw vendor evidence for one enclave.
#[derive(Clone, Debug)]
pub enum Evidence {
    Nitro(Vec<u8>),
    Snp(Vec<u8>),
    Tdx(Vec<u8>),
}

impl Evidence {
    pub fn vendor(&self) -> Vendor {
        match self {
            Evidence::Nitro(_) => Vendor::AwsNitro,
            Evidence::Snp(_) => Vendor::AmdSevSnp,
            Evidence::Tdx(_) => Vendor::IntelTdx,
        }
    }
}

/// One enclave's offer: evidence plus the ephemeral shard key it claims.
#[derive(Clone, Debug)]
pub struct EnclaveOffer {
    pub evidence: Evidence,
    pub shard_pubkey: [u8; 32],
}

/// What the client pins.
#[derive(Clone, Debug, Default)]
pub struct TriadPolicy {
    /// Nitro: pinned SEC1 root key. SNP: VCEK key set. TDX: attestation key set.
    pub nitro_root: Vec<u8>,
    pub snp_vcek_keys: BTreeSet<Vec<u8>>,
    pub tdx_attestation_keys: BTreeSet<Vec<u8>>,
    /// Governance-approved binary measurements (SHA-384) per vendor.
    pub allowed_measurements: BTreeMap<Vendor, BTreeSet<[u8; 48]>>,
    pub session_nonce: [u8; 32],
}

impl TriadPolicy {
    pub fn verify_offer(&self, offer: &EnclaveOffer) -> Result<QuoteEnvelope, TriadError> {
        let vendor = offer.evidence.vendor();
        let claims = match &offer.evidence {
            Evidence::Nitro(d) => verify_nitro(d, &self.nitro_root)?,
            Evidence::Snp(d) => verify_snp(d, &self.snp_vcek_keys)?,
            Evidence::Tdx(d) => verify_tdx(d, &self.tdx_attestation_keys)?,
        };
        let ok = self.allowed_measurements.get(&vendor).is_some_and(|s| s.contains(&claims.measurement));
        if !ok {
            return Err(TriadError::UnpinnedMeasurement(vendor));
        }
        if claims.report_data != report_data_binding(&self.session_nonce, &offer.shard_pubkey) {
            return Err(TriadError::ReportDataMismatch(vendor));
        }
        Ok(QuoteEnvelope {
            vendor,
            measurement_sha384: claims.measurement,
            shard_pubkey: offer.shard_pubkey,
            nonce: self.session_nonce,
        })
    }

    /// Exactly three offers, one per vendor (`distinct_vendors == 3`), every one verified, shard keys
    /// distinct. Returns the envelopes ordered by vendor.
    pub fn verify_triad(&self, offers: &[EnclaveOffer]) -> Result<[QuoteEnvelope; 3], TriadError> {
        let mut envs = Vec::new();
        let mut keys = BTreeSet::new();
        for o in offers {
            let e = self.verify_offer(o)?;
            if !keys.insert(e.shard_pubkey) {
                return Err(TriadError::DuplicateShardKey);
            }
            envs.push(e);
        }
        let vendors: BTreeSet<_> = envs.iter().map(|e| e.vendor).collect();
        if vendors.len() != 3 || envs.len() != 3 {
            return Err(TriadError::VendorCount { have: vendors.len(), need: 3 });
        }
        envs.sort_by_key(|e| e.vendor);
        Ok(envs.try_into().unwrap())
    }
}

/// Privacy of the session seed holds unless every enclave of an accepted triad is broken: some enclave's
/// vendor must lie outside `broken`.
pub fn seed_private(envs: &[QuoteEnvelope; 3], broken: &BTreeSet<Vendor>) -> bool {
    envs.iter().any(|e| !broken.contains(&e.vendor))
}

// ---------------------------------------------------------------------------------------------
// Synthetic fixtures (test keys; NOT vendor evidence)
// ---------------------------------------------------------------------------------------------

pub mod fixtures {
    use super::*;
    use p384::ecdsa::signature::Signer as _;

    pub fn p384_key(tag: &str) -> p384::ecdsa::SigningKey {
        let mut ctr = 0u32;
        loop {
            let mut h = Sha384::new();
            h.update(b"DRAGONSBREATH/TRIAD/FIXTURE/");
            h.update(tag.as_bytes());
            h.update(ctr.to_le_bytes());
            if let Ok(k) = p384::ecdsa::SigningKey::from_slice(&h.finalize()) {
                return k;
            }
            ctr += 1;
        }
    }
    pub fn p256_key(tag: &str) -> p256::ecdsa::SigningKey {
        let mut ctr = 0u32;
        loop {
            let mut h = Sha256::new();
            h.update(b"DRAGONSBREATH/TRIAD/FIXTURE/");
            h.update(tag.as_bytes());
            h.update(ctr.to_le_bytes());
            if let Ok(k) = p256::ecdsa::SigningKey::from_slice(&h.finalize()) {
                return k;
            }
            ctr += 1;
        }
    }
    pub fn sec1(k: &p384::ecdsa::SigningKey) -> Vec<u8> {
        k.verifying_key().to_encoded_point(false).as_bytes().to_vec()
    }

    pub struct Rig {
        pub nitro_root: p384::ecdsa::SigningKey,
        pub nitro_leaf: p384::ecdsa::SigningKey,
        pub snp_vcek: p384::ecdsa::SigningKey,
        pub tdx_ak: p256::ecdsa::SigningKey,
    }

    impl Rig {
        pub fn new() -> Rig {
            Rig {
                nitro_root: p384_key("nitro-root"),
                nitro_leaf: p384_key("nitro-leaf"),
                snp_vcek: p384_key("snp-vcek"),
                tdx_ak: p256_key("tdx-ak"),
            }
        }
        pub fn policy(&self, nonce: [u8; 32], bins: [&[u8]; 3]) -> TriadPolicy {
            let mut allowed = BTreeMap::new();
            allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(bins[0])]));
            allowed.insert(Vendor::IntelTdx, BTreeSet::from([sha384(bins[1])]));
            allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(bins[2])]));
            let ak = {
                let mut v = vec![0x04u8];
                v.extend_from_slice(&self.tdx_ak.verifying_key().to_encoded_point(false).as_bytes()[1..]);
                v
            };
            TriadPolicy {
                nitro_root: sec1(&self.nitro_root),
                snp_vcek_keys: BTreeSet::from([sec1(&self.snp_vcek)]),
                tdx_attestation_keys: BTreeSet::from([ak]),
                allowed_measurements: allowed,
                session_nonce: nonce,
            }
        }

        pub fn nitro(&self, binary: &[u8], rd: [u8; 64], ts_ms: u64) -> Evidence {
            self.nitro_signed_by(binary, rd, ts_ms, &self.nitro_leaf)
        }

        /// Nitro evidence whose COSE signature is made by `signer`, which need not be the chain's leaf key.
        pub fn nitro_signed_by(&self, binary: &[u8], rd: [u8; 64], ts_ms: u64, signer: &p384::ecdsa::SigningKey) -> Evidence {
            let link = |parent: &p384::ecdsa::SigningKey, child: &p384::ecdsa::SigningKey| {
                let pk = sec1(child);
                let mut m = CHAIN_DOMAIN.to_vec();
                m.extend_from_slice(&pk);
                let s: p384::ecdsa::Signature = parent.sign(&m);
                let mut v = pk;
                v.extend_from_slice(&s.to_bytes());
                v
            };
            let leaf = link(&self.nitro_root, &self.nitro_leaf);
            let pcrs = (0..3u64)
                .map(|i| {
                    let m = if i == 0 { sha384(binary) } else { sha384(&[i as u8]) };
                    (Cbor::Uint(i), Cbor::Bytes(m.to_vec()))
                })
                .collect();
            let payload = Cbor::Map(vec![
                (Cbor::Text("module_id".into()), Cbor::Text("i-fixture-enc0".into())),
                (Cbor::Text("digest".into()), Cbor::Text("SHA384".into())),
                (Cbor::Text("timestamp".into()), Cbor::Uint(ts_ms)),
                (Cbor::Text("pcrs".into()), Cbor::Map(pcrs)),
                (Cbor::Text("certificate".into()), Cbor::Bytes(leaf)),
                (Cbor::Text("cabundle".into()), Cbor::Array(vec![Cbor::Bytes(sec1(&self.nitro_root))])),
                (Cbor::Text("user_data".into()), Cbor::Bytes(rd.to_vec())),
            ])
            .to_vec();
            let protected = Cbor::Map(vec![(Cbor::Uint(1), Cbor::Neg(-35))]).to_vec();
            let sig: p384::ecdsa::Signature = signer.sign(&cose_sig_structure(&protected, &payload));
            Evidence::Nitro(
                Cbor::Array(vec![
                    Cbor::Bytes(protected),
                    Cbor::Map(vec![]),
                    Cbor::Bytes(payload),
                    Cbor::Bytes(sig.to_bytes().to_vec()),
                ])
                .to_vec(),
            )
        }

        pub fn snp(&self, binary: &[u8], rd: [u8; 64]) -> Evidence {
            let mut r = vec![0u8; SNP_REPORT_LEN];
            r[0..4].copy_from_slice(&2u32.to_le_bytes());
            r[0x34..0x38].copy_from_slice(&1u32.to_le_bytes());
            r[0x50..0x90].copy_from_slice(&rd);
            r[0x90..0xC0].copy_from_slice(&sha384(binary));
            let sig: p384::ecdsa::Signature = self.snp_vcek.sign(&r[..SNP_SIGNED_LEN]);
            let b = sig.to_bytes();
            for i in 0..48 {
                r[0x2A0 + i] = b[47 - i];
                r[0x2A0 + 72 + i] = b[48 + 47 - i];
            }
            Evidence::Snp(r)
        }

        pub fn tdx(&self, binary: &[u8], rd: [u8; 64]) -> Evidence {
            use p256::ecdsa::signature::Signer as _;
            let mut q = vec![0u8; TDX_HEADER + TDX_BODY];
            q[0..2].copy_from_slice(&4u16.to_le_bytes());
            q[2..4].copy_from_slice(&2u16.to_le_bytes());
            q[4..8].copy_from_slice(&0x81u32.to_le_bytes());
            q[TDX_MRTD..TDX_MRTD + 48].copy_from_slice(&sha384(binary));
            q[TDX_REPORTDATA..TDX_REPORTDATA + 64].copy_from_slice(&rd);
            let sig: p256::ecdsa::Signature = self.tdx_ak.sign(&q);
            let pk = self.tdx_ak.verifying_key().to_encoded_point(false);
            let mut sd = sig.to_bytes().to_vec();
            sd.extend_from_slice(&pk.as_bytes()[1..]);
            q.extend_from_slice(&(sd.len() as u32).to_le_bytes());
            q.extend_from_slice(&sd);
            Evidence::Tdx(q)
        }

        /// A full honest triad for `nonce`, running `bins` (SNP, TDX, Nitro).
        pub fn offers(&self, nonce: [u8; 32], bins: [&[u8]; 3]) -> Vec<EnclaveOffer> {
            let keys = [[0xA1u8; 32], [0xB2u8; 32], [0xC3u8; 32]];
            vec![
                EnclaveOffer {
                    evidence: self.snp(bins[0], report_data_binding(&nonce, &keys[0])),
                    shard_pubkey: keys[0],
                },
                EnclaveOffer {
                    evidence: self.tdx(bins[1], report_data_binding(&nonce, &keys[1])),
                    shard_pubkey: keys[1],
                },
                EnclaveOffer {
                    evidence: self.nitro(bins[2], report_data_binding(&nonce, &keys[2]), 1_780_000_000_000),
                    shard_pubkey: keys[2],
                },
            ]
        }
    }

    impl Default for Rig {
        fn default() -> Self {
            Self::new()
        }
    }
}



// ---------------------------------------------------------------------------------------------
// Condenser seed provisioning
// ---------------------------------------------------------------------------------------------

/// Remembers which session nonces already produced a seed, so one attested triad cannot be replayed into a
/// second provisioning.
#[derive(Debug, Default)]
pub struct NonceLedger(BTreeSet<[u8; 32]>);

impl NonceLedger {
    pub fn new() -> Self {
        Self::default()
    }
    /// Marks `nonce` used; fails if it already was.
    pub fn consume(&mut self, nonce: &[u8; 32]) -> Result<(), TriadError> {
        if self.0.insert(*nonce) {
            Ok(())
        } else {
            Err(TriadError::ReplayedNonce)
        }
    }
}

/// The condenser seed, held as three per-enclave contributions in vendor order (SNP, TDX, Nitro).
///
/// The seed is the XOR of the three contributions, and every derived stream used for masking is the
/// element-wise `M31` sum of three streams, one keyed by each contribution. If at least one enclave keeps
/// its contribution secret and uniform, the seed and every joint stream stay uniform from the view of the
/// other two, however much they collude: for fixed values of the other two contributions the map
/// `honest contribution -> seed` is a bijection (`x -> x xor c`), and likewise `x -> x + c` over `M31`.
/// So privacy survives any two of the three vendors being compromised.
///
/// Each contribution is generated inside its enclave. In deployment it reaches the combiner sealed to the
/// enclave's attested shard key; the sealing transport is not part of this module.
pub struct TriadSeed {
    pub envelopes: [QuoteEnvelope; 3],
    shares: [[u8; 32]; 3],
}

impl TriadSeed {
    /// Verifies the 3-of-3 triad under `policy`, burns the session nonce in `ledger`, and only then accepts the
    /// contributions (`contributions[i]` belongs to the enclave of vendor order `i`).
    pub fn provision(
        policy: &TriadPolicy,
        ledger: &mut NonceLedger,
        offers: &[EnclaveOffer],
        contributions: [[u8; 32]; 3],
    ) -> Result<TriadSeed, TriadError> {
        let envelopes = policy.verify_triad(offers)?;
        ledger.consume(&policy.session_nonce)?;
        Ok(TriadSeed { envelopes, shares: contributions })
    }

    /// `c_0 xor c_1 xor c_2`.
    pub fn seed(&self) -> [u8; 32] {
        let mut s = [0u8; 32];
        for sh in &self.shares {
            for (a, b) in s.iter_mut().zip(sh) {
                *a ^= b;
            }
        }
        s
    }

    /// XOF keyed by the combined seed and `label`.
    pub fn xof(&self, label: &[&[u8]]) -> Xof {
        let seed = self.seed();
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/TRIAD/SEED/v1", &seed];
        parts.extend_from_slice(label);
        Xof::new(&parts)
    }

    fn share_xof(&self, e: usize, label: &[&[u8]]) -> Xof {
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/TRIAD/SHARE/v1", &self.shares[e]];
        parts.extend_from_slice(label);
        Xof::new(&parts)
    }

    /// Uniform `M31` matrix that is the sum of one stream per enclave.
    pub fn joint_mat(&self, label: &[&[u8]], r: usize, c: usize) -> Mat {
        let mut m = Mat::zeros(r, c);
        for e in 0..3 {
            m.add_assign(&Mat::rand(r, c, &mut self.share_xof(e, label)));
        }
        m
    }

    /// `n` uniform `M31` elements, the sum of one stream per enclave.
    pub fn joint_m31(&self, label: &[&[u8]], n: usize) -> Vec<u32> {
        let mut out = vec![0u32; n];
        for e in 0..3 {
            let mut x = self.share_xof(e, label);
            for o in out.iter_mut() {
                *o = fadd(*o, x.m31());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::fixtures::*;
    use super::*;

    const BINS: [&[u8]; 3] = [b"snp-condenser-v1", b"tdx-condenser-v1", b"nitro-condenser-v1"];
    const NONCE: [u8; 32] = [7u8; 32];

    fn flip(ev: &mut Evidence, i: usize) {
        match ev {
            Evidence::Nitro(b) | Evidence::Snp(b) | Evidence::Tdx(b) => b[i] ^= 1,
        }
    }

    #[test]
    fn honest_triad_verifies() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let envs = pol.verify_triad(&rig.offers(NONCE, BINS)).unwrap();
        assert_eq!(envs.clone().map(|e| e.vendor), [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]);
        assert!(envs.iter().all(|e| e.nonce == NONCE));
        assert_eq!(envs[0].measurement_sha384, sha384(BINS[0]));
    }

    #[test]
    fn two_vendors_is_not_a_triad() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let mut offers = rig.offers(NONCE, BINS);
        offers.truncate(2);
        assert_eq!(pol.verify_triad(&offers), Err(TriadError::VendorCount { have: 2, need: 3 }));
        // two SNP enclaves + one TDX: three offers but two vendors
        let mut offers = rig.offers(NONCE, BINS);
        let k = [0x55u8; 32];
        offers[2] = EnclaveOffer { evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &k)), shard_pubkey: k };
        assert_eq!(pol.verify_triad(&offers), Err(TriadError::VendorCount { have: 2, need: 3 }));
        // four offers (one vendor twice) is also not a triad
        let mut offers = rig.offers(NONCE, BINS);
        let k = [0x66u8; 32];
        offers.push(EnclaveOffer { evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &k)), shard_pubkey: k });
        assert!(matches!(pol.verify_triad(&offers), Err(TriadError::VendorCount { need: 3, .. })));
    }

    #[test]
    fn wrong_measurement_is_rejected_per_vendor() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let rd = report_data_binding(&NONCE, &k);
        for (ev, v) in [
            (rig.snp(b"evil", rd), Vendor::AmdSevSnp),
            (rig.tdx(b"evil", rd), Vendor::IntelTdx),
            (rig.nitro(b"evil", rd, 1), Vendor::AwsNitro),
        ] {
            assert_eq!(
                pol.verify_offer(&EnclaveOffer { evidence: ev, shard_pubkey: k }),
                Err(TriadError::UnpinnedMeasurement(v))
            );
        }
        // a binary that is pinned for another vendor does not count for this one
        let off = EnclaveOffer { evidence: rig.snp(BINS[1], rd), shard_pubkey: k };
        assert_eq!(pol.verify_offer(&off), Err(TriadError::UnpinnedMeasurement(Vendor::AmdSevSnp)));
    }

    #[test]
    fn wrong_vendor_key_is_a_bad_signature() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let rd = report_data_binding(&NONCE, &k);
        let rogue = Rig { snp_vcek: p384_key("rogue-vcek"), tdx_ak: p256_key("rogue-ak"), ..Rig::new() };
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: rogue.snp(BINS[0], rd), shard_pubkey: k }),
            Err(TriadError::BadSignature(Vendor::AmdSevSnp))
        );
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: rogue.tdx(BINS[1], rd), shard_pubkey: k }),
            Err(TriadError::BadSignature(Vendor::IntelTdx))
        );
        // Nitro: a different root, and a leaf signed by a key that is not the chain's
        let rogue = Rig { nitro_root: p384_key("rogue-root"), ..Rig::new() };
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: rogue.nitro(BINS[2], rd, 1), shard_pubkey: k }),
            Err(TriadError::UnpinnedRoot(Vendor::AwsNitro))
        );
        // a COSE signature by a key other than the chain's leaf
        let stranger = p384_key("stranger");
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: rig.nitro_signed_by(BINS[2], rd, 1, &stranger), shard_pubkey: k }),
            Err(TriadError::BadSignature(Vendor::AwsNitro))
        );
        // the pinned-key evidence of one vendor never validates as another's
        let Evidence::Snp(r) = rig.snp(BINS[0], rd) else { unreachable!() };
        assert!(pol.verify_offer(&EnclaveOffer { evidence: Evidence::Tdx(r), shard_pubkey: k }).is_err());
    }

    #[test]
    fn flipped_bits_anywhere_that_matters_are_rejected() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        for off in rig.offers(NONCE, BINS) {
            let (positions, len): (Vec<usize>, usize) = match &off.evidence {
                Evidence::Snp(b) => (vec![0x50, 0x90, 0x2A0, 0x2A0 + 80, 0x34], b.len()),
                Evidence::Tdx(b) => (vec![TDX_MRTD, TDX_REPORTDATA, b.len() - 3, b.len() - 70], b.len()),
                Evidence::Nitro(b) => (vec![b.len() - 5, b.len() / 2, 30], b.len()),
            };
            assert!(positions.iter().all(|&p| p < len));
            for p in positions {
                let mut bad = off.clone();
                flip(&mut bad.evidence, p);
                assert!(pol.verify_offer(&bad).is_err(), "flip at {p} accepted for {:?}", off.evidence.vendor());
            }
        }
    }

    #[test]
    fn truncated_evidence_is_rejected() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        for off in rig.offers(NONCE, BINS) {
            let full = match &off.evidence {
                Evidence::Snp(b) | Evidence::Tdx(b) | Evidence::Nitro(b) => b.clone(),
            };
            for cut in [1usize, 7, 64, full.len() / 2] {
                let short = full[..full.len() - cut].to_vec();
                let ev = match off.evidence {
                    Evidence::Snp(_) => Evidence::Snp(short),
                    Evidence::Tdx(_) => Evidence::Tdx(short),
                    Evidence::Nitro(_) => Evidence::Nitro(short),
                };
                assert!(
                    matches!(pol.verify_offer(&EnclaveOffer { evidence: ev, shard_pubkey: off.shard_pubkey }), Err(TriadError::Parse(_))),
                    "cut {cut}"
                );
            }
            // trailing garbage is rejected too
            let mut long = full.clone();
            long.push(0);
            let ev = match off.evidence {
                Evidence::Snp(_) => Evidence::Snp(long),
                Evidence::Tdx(_) => Evidence::Tdx(long),
                Evidence::Nitro(_) => Evidence::Nitro(long),
            };
            assert!(pol.verify_offer(&EnclaveOffer { evidence: ev, shard_pubkey: off.shard_pubkey }).is_err());
        }
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: Evidence::Snp(vec![0; SNP_REPORT_LEN - 1]), shard_pubkey: [0; 32] }),
            Err(TriadError::Parse("SNP report must be 1184 bytes"))
        );
    }

    #[test]
    fn stale_nonce_and_swapped_shard_key_are_rejected() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let old = report_data_binding(&[9u8; 32], &k);
        for ev in [rig.snp(BINS[0], old), rig.tdx(BINS[1], old), rig.nitro(BINS[2], old, 1)] {
            let v = ev.vendor();
            assert_eq!(
                pol.verify_offer(&EnclaveOffer { evidence: ev, shard_pubkey: k }),
                Err(TriadError::ReportDataMismatch(v))
            );
        }
        let rd = report_data_binding(&NONCE, &k);
        assert_eq!(
            pol.verify_offer(&EnclaveOffer { evidence: rig.snp(BINS[0], rd), shard_pubkey: [2u8; 32] }),
            Err(TriadError::ReportDataMismatch(Vendor::AmdSevSnp))
        );
        // a whole honest triad recorded under one nonce does not verify under the next session's policy
        let recorded = rig.offers(NONCE, BINS);
        let next = rig.policy([8u8; 32], BINS);
        assert!(next.verify_triad(&recorded).is_err());
    }

    #[test]
    fn duplicate_shard_keys_rejected() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [4u8; 32];
        let rd = report_data_binding(&NONCE, &k);
        let offers = vec![
            EnclaveOffer { evidence: rig.snp(BINS[0], rd), shard_pubkey: k },
            EnclaveOffer { evidence: rig.tdx(BINS[1], rd), shard_pubkey: k },
            EnclaveOffer { evidence: rig.nitro(BINS[2], rd, 1), shard_pubkey: k },
        ];
        assert_eq!(pol.verify_triad(&offers), Err(TriadError::DuplicateShardKey));
    }

    #[test]
    fn seed_privacy_needs_one_unbroken_vendor() {
        let rig = Rig::new();
        let envs = rig.policy(NONCE, BINS).verify_triad(&rig.offers(NONCE, BINS)).unwrap();
        let two = BTreeSet::from([Vendor::AmdSevSnp, Vendor::IntelTdx]);
        let three = BTreeSet::from([Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]);
        assert!(seed_private(&envs, &two));
        assert!(!seed_private(&envs, &three));
    }

    #[test]
    fn cbor_roundtrip() {
        let v = Cbor::Map(vec![
            (Cbor::Text("a".into()), Cbor::Array(vec![Cbor::Uint(0), Cbor::Uint(300), Cbor::Uint(70000), Cbor::Neg(-35)])),
            (Cbor::Uint(1), Cbor::Bytes(vec![1, 2, 3])),
        ]);
        assert_eq!(Cbor::decode(&v.to_vec()).unwrap(), v);
        assert!(Cbor::decode(&[0x9f, 0xff]).is_err());
    }

    fn contributions(tag: u8) -> [[u8; 32]; 3] {
        let mut c = [[0u8; 32]; 3];
        for (e, s) in c.iter_mut().enumerate() {
            let mut x = Xof::new(&[b"test-contribution", &[tag, e as u8]]);
            x.bytes(s);
        }
        c
    }

    #[test]
    fn provisioning_gates_on_the_triad_and_burns_the_nonce() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let mut ledger = NonceLedger::new();
        let mut bad = rig.offers(NONCE, BINS);
        bad.pop();
        assert!(TriadSeed::provision(&pol, &mut ledger, &bad, contributions(0)).is_err());
        // a failed attempt does not burn the nonce
        let seed = TriadSeed::provision(&pol, &mut ledger, &rig.offers(NONCE, BINS), contributions(0)).unwrap();
        assert_eq!(seed.envelopes[2].vendor, Vendor::AwsNitro);
        assert!(TriadSeed::provision(&pol, &mut ledger, &rig.offers(NONCE, BINS), contributions(1)).is_err());
        match TriadSeed::provision(&pol, &mut ledger, &rig.offers(NONCE, BINS), contributions(1)) {
            Err(e) => assert_eq!(e, TriadError::ReplayedNonce),
            Ok(_) => panic!("replay accepted"),
        }
    }

    /// Rank of a GF(2) matrix given as rows of bits.
    fn gf2_rank(mut rows: Vec<Vec<u8>>) -> usize {
        let cols = rows.first().map_or(0, |r| r.len());
        let mut rank = 0;
        for c in 0..cols {
            let Some(p) = (rank..rows.len()).find(|&r| rows[r][c] == 1) else { continue };
            rows.swap(rank, p);
            for r in 0..rows.len() {
                if r != rank && rows[r][c] == 1 {
                    let pivot = rows[rank].clone();
                    for (a, b) in rows[r].iter_mut().zip(&pivot) {
                        *a ^= b;
                    }
                }
            }
            rank += 1;
        }
        rank
    }

    /// The seed is a GF(2)-linear function of the 768 contribution bits: `seed = [I I I] * (c0, c1, c2)`.
    /// From the view of a coalition that knows the contributions of some enclaves, the seed is a constant
    /// plus the linear image of the remaining enclaves' bits. Uniform input through a full-row-rank map is
    /// uniform output, so the seed is uniform exactly when the honest columns have rank 256.
    #[test]
    fn seed_is_uniform_when_any_one_enclave_is_honest() {
        let seed_map = |honest: &[usize]| -> Vec<Vec<u8>> {
            (0..256)
                .map(|bit| {
                    let mut row = Vec::new();
                    for e in 0..3 {
                        if honest.contains(&e) {
                            row.extend((0..256).map(|j| u8::from(j == bit)));
                        }
                    }
                    row
                })
                .collect()
        };
        for honest in [vec![0], vec![1], vec![2], vec![0, 1], vec![0, 1, 2]] {
            assert_eq!(gf2_rank(seed_map(&honest)), 256, "honest {honest:?}");
        }
        // with no honest enclave the seed is a function of what the coalition already knows
        assert_eq!(gf2_rank(seed_map(&[])), 0);
    }

    /// Same argument by exhaustion on one byte: fix the two corrupt shares, run the honest share over all 256
    /// values; the seed byte takes every value exactly once.
    #[test]
    fn seed_byte_is_a_bijection_of_the_honest_share() {
        for (c0, c1) in [(0x00u8, 0x00u8), (0xA5, 0x3C), (0xFF, 0x01)] {
            for honest in 0..3 {
                let mut hits = [0u32; 256];
                for x in 0..=255u8 {
                    let mut sh = [c0, c1, 0];
                    sh.swap(2, honest);
                    sh[honest] = x;
                    hits[(sh[0] ^ sh[1] ^ sh[2]) as usize] += 1;
                }
                assert!(hits.iter().all(|&h| h == 1));
            }
        }
    }

    #[test]
    fn joint_streams_are_sums_and_depend_on_every_share() {
        let rig = Rig::new();
        let pol = rig.policy(NONCE, BINS);
        let offers = rig.offers(NONCE, BINS);
        let mk = |c| TriadSeed::provision(&pol, &mut NonceLedger::new(), &offers, c).unwrap();
        let base = contributions(3);
        let s = mk(base);
        let m = s.joint_mat(&[b"mask"], 4, 5);
        let v = s.joint_m31(&[b"mask"], 20);
        assert_eq!(m.d, v);
        // changing only one enclave's contribution changes the joint stream and the seed
        for e in 0..3 {
            let mut c = base;
            c[e][0] ^= 1;
            let t = mk(c);
            assert_ne!(t.joint_m31(&[b"mask"], 20), v);
            assert_ne!(t.seed(), s.seed());
        }
        // a coalition holding two shares can recompute two of the three summands but not the mask
        let mut coalition = base;
        coalition[2] = [0u8; 32];
        assert_ne!(mk(coalition).joint_m31(&[b"mask"], 20), v);
        assert_ne!(s.xof(&[b"a"]).u64(), s.xof(&[b"b"]).u64());
    }
}
