//! Ed448 broker receipts (`KGRCPT01`) for the off-chain audit trail.
//!
//! Every record the broker appends to `audit.log` carries a receipt signed by
//! the broker's Ed448 identity and chained to the previous record's receipt.
//! `Begin` records (and the vault and channel signing records) are agent
//! *admission* receipts: the broker's signed statement that it admitted that
//! caller's effect before performing it. Everything else is an *audit*
//! receipt.
//!
//! The identity is a `dregg_id::node::NodeDescriptor` derived from the master
//! key, so it is stable for the life of the state directory and needs no new
//! custody file. Solana L1 vault signatures stay Ed25519 while `DRGTAB01`
//! inference tabs emit post-quantum `dregg-tab` Keccak-256 PayWord preimages;
//! this key signs nothing that leaves the broker other than these receipts and
//! its own descriptor.
//!
//! Signed body (154 bytes, all integers little-endian):
//!
//! | bytes | field |
//! |---|---|
//! | 8 | magic `KGRCPT01` |
//! | 1 | version (`1`) |
//! | 1 | kind (`1` admission, `2` audit) |
//! | 32 | broker `OperatorId` |
//! | 32 | agent: BLAKE3 digest of the subject the record is about |
//! | 32 | digest: BLAKE3 digest of the record the receipt signs |
//! | 8 | sequence number in the broker's receipt chain |
//! | 8 | record time, unix milliseconds |
//! | 32 | chain hash of the previous receipt (zero for the first) |
//!
//! The 114-byte signature is `Ed448ctx(RECEIPT_CONTEXT, body)`.

use crate::seal::MasterKey;
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SIGNATURE_LEN};
use dregg_id::mlkem768::MlKem768DecapsKey;
use dregg_id::node::{ExecutionDomain, NodeDescriptor, OperatorId};
use dregg_id::x448::X448Secret;
use dregg_id::IdError;
use zeroize::Zeroize;

pub const RECEIPT_MAGIC: [u8; 8] = *b"KGRCPT01";
pub const RECEIPT_VERSION: u8 = 1;
/// RFC 8032 Ed448 context under which receipts are signed.
pub const RECEIPT_CONTEXT: &[u8] = b"keygate/broker-receipt/ed448/v1";

/// Master-key derivation context for the broker's identity seeds.
const IDENTITY_ROOT_CONTEXT: &str = "keygate 2026-12 broker ed448 identity root v1";
const RECORD_DIGEST_CONTEXT: &str = "keygate 2026-12 audit record digest v1";
const CHAIN_HASH_CONTEXT: &str = "keygate 2026-12 broker receipt chain v1";
const AGENT_CONTEXT: &str = "keygate 2026-12 receipt agent subject v1";
const PQ_ROOT_CONTEXT: &str = "keygate 2026-12 broker pq root v1";
/// `NodeDescriptor.epoch` of the derived identity.
pub const IDENTITY_EPOCH: u64 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ReceiptKind {
    /// The broker admitted a caller's effect (upstream call, vault or
    /// channel signature) and recorded it before performing it.
    Admission = 1,
    /// Any other audit record: outcomes and operator actions.
    Audit = 2,
}

impl ReceiptKind {
    pub fn from_u8(v: u8) -> Result<Self, ReceiptError> {
        match v {
            1 => Ok(ReceiptKind::Admission),
            2 => Ok(ReceiptKind::Audit),
            other => Err(ReceiptError::BadKind(other)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ReceiptError {
    #[error("receipt magic is not KGRCPT01")]
    BadMagic,
    #[error("unsupported receipt version {0}")]
    BadVersion(u8),
    #[error("unknown receipt kind {0}")]
    BadKind(u8),
    #[error("receipt encoding: {0}")]
    Encoding(&'static str),
    #[error("broker descriptor does not verify: {0}")]
    Descriptor(IdError),
    #[error("receipt names a different broker operator than the descriptor")]
    OperatorMismatch,
    #[error("receipt signature does not verify under the broker's Ed448 key")]
    Signature,
}

/// The fields a receipt binds, before signing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptBody {
    pub kind: ReceiptKind,
    pub operator_id: OperatorId,
    pub agent: [u8; 32],
    pub digest: [u8; 32],
    pub seq: u64,
    pub ts_unix_ms: u64,
    pub prev: [u8; 32],
}

/// A signed `KGRCPT01` receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BrokerEd448Receipt {
    pub body: ReceiptBody,
    pub sig: Ed448Signature,
}

impl ReceiptBody {
    pub const LEN: usize = 8 + 1 + 1 + 32 + 32 + 32 + 8 + 8 + 32;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..8].copy_from_slice(&RECEIPT_MAGIC);
        out[8] = RECEIPT_VERSION;
        out[9] = self.kind as u8;
        out[10..42].copy_from_slice(&self.operator_id.0);
        out[42..74].copy_from_slice(&self.agent);
        out[74..106].copy_from_slice(&self.digest);
        out[106..114].copy_from_slice(&self.seq.to_le_bytes());
        out[114..122].copy_from_slice(&self.ts_unix_ms.to_le_bytes());
        out[122..154].copy_from_slice(&self.prev);
        out
    }

    pub fn from_bytes(b: &[u8; Self::LEN]) -> Result<Self, ReceiptError> {
        if b[0..8] != RECEIPT_MAGIC {
            return Err(ReceiptError::BadMagic);
        }
        if b[8] != RECEIPT_VERSION {
            return Err(ReceiptError::BadVersion(b[8]));
        }
        let kind = ReceiptKind::from_u8(b[9])?;
        let arr32 = |r: std::ops::Range<usize>| -> [u8; 32] {
            let mut a = [0u8; 32];
            a.copy_from_slice(&b[r]);
            a
        };
        let u64_at = |at: usize| -> u64 {
            let mut a = [0u8; 8];
            a.copy_from_slice(&b[at..at + 8]);
            u64::from_le_bytes(a)
        };
        Ok(ReceiptBody {
            kind,
            operator_id: OperatorId(arr32(10..42)),
            agent: arr32(42..74),
            digest: arr32(74..106),
            seq: u64_at(106),
            ts_unix_ms: u64_at(114),
            prev: arr32(122..154),
        })
    }
}

impl BrokerEd448Receipt {
    pub const WIRE_LEN: usize = ReceiptBody::LEN + SIGNATURE_LEN;
    /// Length of the lowercase-hex form carried in an audit line.
    pub const HEX_LEN: usize = 2 * Self::WIRE_LEN;

    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[..ReceiptBody::LEN].copy_from_slice(&self.body.to_bytes());
        out[ReceiptBody::LEN..].copy_from_slice(&self.sig.0);
        out
    }

    pub fn from_bytes(b: &[u8; Self::WIRE_LEN]) -> Result<Self, ReceiptError> {
        let mut body = [0u8; ReceiptBody::LEN];
        body.copy_from_slice(&b[..ReceiptBody::LEN]);
        let mut sig = [0u8; SIGNATURE_LEN];
        sig.copy_from_slice(&b[ReceiptBody::LEN..]);
        Ok(BrokerEd448Receipt {
            body: ReceiptBody::from_bytes(&body)?,
            sig: Ed448Signature(sig),
        })
    }

    pub fn to_hex(&self) -> String {
        hex::encode(self.to_bytes())
    }

    /// Parse the exact lowercase-hex form `to_hex` writes.
    pub fn from_hex(s: &str) -> Result<Self, ReceiptError> {
        if s.len() != Self::HEX_LEN || s.bytes().any(|c| c.is_ascii_uppercase()) {
            return Err(ReceiptError::Encoding(
                "receipt hex has the wrong length or case",
            ));
        }
        let mut raw = [0u8; Self::WIRE_LEN];
        hex::decode_to_slice(s, &mut raw)
            .map_err(|_| ReceiptError::Encoding("receipt is not hex"))?;
        Self::from_bytes(&raw)
    }

    /// The value the next receipt in the chain carries as `prev`.
    pub fn chain_hash(&self) -> [u8; 32] {
        blake3::derive_key(CHAIN_HASH_CONTEXT, &self.to_bytes())
    }

    /// Verify against the broker's descriptor: the descriptor itself must
    /// verify (its `OperatorId` is `OperatorId::derive(ed448_pk, pq_root)`
    /// and it is self-signed), the receipt must name that operator, and the
    /// signature must verify under the descriptor's `ed448_pk`.
    pub fn verify(&self, broker: &NodeDescriptor) -> Result<(), ReceiptError> {
        broker
            .verify_descriptor()
            .map_err(ReceiptError::Descriptor)?;
        self.verify_with_verified_descriptor(broker)
    }

    /// As [`verify`](Self::verify), for a descriptor the caller has already
    /// verified (the audit-log walker checks it once, not per record).
    pub fn verify_with_verified_descriptor(
        &self,
        broker: &NodeDescriptor,
    ) -> Result<(), ReceiptError> {
        if OperatorId::derive(&broker.ed448_pk, &broker.pq_root) != broker.operator_id {
            return Err(ReceiptError::Descriptor(IdError::OperatorIdMismatch));
        }
        if self.body.operator_id != broker.operator_id {
            return Err(ReceiptError::OperatorMismatch);
        }
        broker
            .ed448_pk
            .verify_ctx_strict(RECEIPT_CONTEXT, &self.body.to_bytes(), &self.sig)
            .map_err(|_| ReceiptError::Signature)
    }
}

/// Digest of the bytes of one audit record, as bound into its receipt.
pub fn record_digest(record: &[u8]) -> [u8; 32] {
    blake3::derive_key(RECORD_DIGEST_CONTEXT, record)
}

/// The receipt `agent` field: a digest of length-prefixed subject parts
/// (e.g. `["seat", seat, uid]`).
pub fn agent_subject(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(AGENT_CONTEXT);
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

/// The broker's Ed448 receipt-signing identity.
pub struct BrokerIdentity {
    key: Ed448SigningKey,
    descriptor: NodeDescriptor,
}

impl std::fmt::Debug for BrokerIdentity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BrokerIdentity")
            .field("operator_id", &hex::encode(self.descriptor.operator_id.0))
            .finish_non_exhaustive()
    }
}

impl BrokerIdentity {
    /// The identity bound to a state directory: every key is derived from
    /// the master key, so it is never written or exported.
    pub fn from_master(master: &MasterKey) -> Self {
        let root = master.derive(IDENTITY_ROOT_CONTEXT);
        let mut root32 = [0u8; 32];
        root32.copy_from_slice(root.expose());
        let identity = Self::from_root(&root32);
        root32.zeroize();
        identity
    }

    /// Deterministic identity from a 32-byte root (tests, and `from_master`).
    pub fn from_root(root: &[u8; 32]) -> Self {
        let expand = |label: &[u8], out: &mut [u8]| {
            let mut h = blake3::Hasher::new_keyed(root);
            h.update(label);
            h.finalize_xof().fill(out);
        };
        let mut ed_seed = [0u8; 57];
        expand(b"ed448 signing seed", &mut ed_seed);
        let key = Ed448SigningKey::from_seed(ed_seed);
        ed_seed.zeroize();

        let mut x_seed = [0u8; 56];
        expand(b"x448 secret", &mut x_seed);
        let x448_pk = X448Secret::from_bytes(x_seed).public_key();
        x_seed.zeroize();

        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        expand(b"ml-kem-768 d", &mut d);
        expand(b"ml-kem-768 z", &mut z);
        let kem = MlKem768DecapsKey::keygen_from_seed(&d, &z);
        d.zeroize();
        z.zeroize();
        let mlkem768_ek_hash = kem.encapsulation_key_hash();
        // The broker's post-quantum anchor is its ML-KEM-768 encapsulation
        // key; `pq_root` commits to it so `OperatorId` binds both halves.
        let pq_root = blake3::derive_key(PQ_ROOT_CONTEXT, kem.encapsulation_key());

        let mut operator_tag = [0u8; 16];
        expand(b"operator tag", &mut operator_tag);
        let descriptor = NodeDescriptor::sign_descriptor(
            &key,
            x448_pk,
            mlkem768_ek_hash,
            pq_root,
            ExecutionDomain::BareMetal {
                asn: 0,
                operator_tag,
            },
            0,
            IDENTITY_EPOCH,
        );
        BrokerIdentity { key, descriptor }
    }

    pub fn descriptor(&self) -> &NodeDescriptor {
        &self.descriptor
    }

    pub fn operator_id(&self) -> OperatorId {
        self.descriptor.operator_id
    }

    /// Sign a receipt body. `body.operator_id` is overwritten with this
    /// broker's, so a receipt can only ever name its signer.
    pub fn sign(&self, mut body: ReceiptBody) -> BrokerEd448Receipt {
        body.operator_id = self.descriptor.operator_id;
        let sig = match self.key.sign_ctx(RECEIPT_CONTEXT, &body.to_bytes()) {
            Ok(sig) => sig,
            // RECEIPT_CONTEXT is a constant well under 255 bytes.
            Err(_) => unreachable!("receipt context fits RFC 8032"),
        };
        BrokerEd448Receipt { body, sig }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn identity(n: u8) -> BrokerIdentity {
        BrokerIdentity::from_root(&[n; 32])
    }

    fn sample(id: &BrokerIdentity) -> BrokerEd448Receipt {
        id.sign(ReceiptBody {
            kind: ReceiptKind::Admission,
            operator_id: OperatorId([0; 32]),
            agent: agent_subject(&[b"seat", b"alice", &4242u32.to_le_bytes()]),
            digest: record_digest(br#"{"ts_unix_ms":1,"event":"begin"}"#),
            seq: 7,
            ts_unix_ms: 1_765_000_000_000,
            prev: [0x5a; 32],
        })
    }

    #[test]
    fn receipt_round_trips_and_verifies() {
        let id = identity(1);
        let desc = *id.descriptor();
        desc.verify_descriptor().unwrap();
        assert_eq!(
            desc.operator_id,
            OperatorId::derive(&desc.ed448_pk, &desc.pq_root)
        );
        let r = sample(&id);
        assert_eq!(r.body.operator_id, desc.operator_id);
        r.verify(&desc).unwrap();
        let bytes = r.to_bytes();
        assert_eq!(bytes.len(), 268);
        assert_eq!(&bytes[..8], b"KGRCPT01");
        assert_eq!(BrokerEd448Receipt::from_bytes(&bytes).unwrap(), r);
        assert_eq!(BrokerEd448Receipt::from_hex(&r.to_hex()).unwrap(), r);
        // The identity is a pure function of its root.
        assert_eq!(*identity(1).descriptor(), desc);
        assert_ne!(identity(2).operator_id(), desc.operator_id);
    }

    #[test]
    fn tampering_any_field_is_rejected() {
        let id = identity(1);
        let desc = *id.descriptor();
        let r = sample(&id);
        let flips: [fn(&mut ReceiptBody); 7] = [
            |b| b.kind = ReceiptKind::Audit,
            |b| b.operator_id.0[0] ^= 1,
            |b| b.agent[31] ^= 1,
            |b| b.digest[0] ^= 1,
            |b| b.seq += 1,
            |b| b.ts_unix_ms -= 1,
            |b| b.prev[7] ^= 1,
        ];
        for (i, flip) in flips.iter().enumerate() {
            let mut t = r;
            flip(&mut t.body);
            assert!(t.verify(&desc).is_err(), "field {i} tamper accepted");
        }
        // Every byte of the wire form, signature included.
        let wire = r.to_bytes();
        for i in 0..wire.len() {
            let mut w = wire;
            w[i] ^= 0x01;
            if let Ok(t) = BrokerEd448Receipt::from_bytes(&w) {
                assert!(t.verify(&desc).is_err(), "byte {i} tamper accepted");
            }
        }
    }

    #[test]
    fn malformed_encodings_are_rejected() {
        let r = sample(&identity(1));
        let mut w = r.to_bytes();
        w[0] = b'X';
        assert_eq!(
            BrokerEd448Receipt::from_bytes(&w),
            Err(ReceiptError::BadMagic)
        );
        let mut w = r.to_bytes();
        w[8] = 2;
        assert_eq!(
            BrokerEd448Receipt::from_bytes(&w),
            Err(ReceiptError::BadVersion(2))
        );
        let mut w = r.to_bytes();
        w[9] = 3;
        assert_eq!(
            BrokerEd448Receipt::from_bytes(&w),
            Err(ReceiptError::BadKind(3))
        );
        let h = r.to_hex();
        assert!(BrokerEd448Receipt::from_hex(&h[1..]).is_err());
        assert!(BrokerEd448Receipt::from_hex(&h.to_ascii_uppercase()).is_err());
    }

    #[test]
    fn wrong_key_is_rejected() {
        let r = sample(&identity(1));
        let other = *identity(2).descriptor();
        assert_eq!(r.verify(&other), Err(ReceiptError::OperatorMismatch));
        // Same operator id claimed, different key: the signature fails.
        let mut forged = *identity(2).descriptor();
        forged.operator_id = r.body.operator_id;
        assert!(r.verify(&forged).is_err());
        // A receipt signed by another key under this operator id.
        let mut by_other = identity(2).sign(r.body);
        by_other.body.operator_id = r.body.operator_id;
        assert_eq!(
            by_other.verify(identity(1).descriptor()),
            Err(ReceiptError::Signature)
        );
    }

    #[test]
    fn descriptor_mismatch_is_rejected() {
        let id = identity(1);
        let r = sample(&id);
        let good = *id.descriptor();

        // pq_root swapped: OperatorId no longer derives from (pk, pq_root).
        let mut d = good;
        d.pq_root[0] ^= 1;
        assert!(matches!(r.verify(&d), Err(ReceiptError::Descriptor(_))));
        assert!(matches!(
            r.verify_with_verified_descriptor(&d),
            Err(ReceiptError::Descriptor(IdError::OperatorIdMismatch))
        ));

        // ed448_pk swapped for another valid key: OperatorId mismatch.
        let mut d = good;
        d.ed448_pk = identity(2).descriptor().ed448_pk;
        assert!(matches!(r.verify(&d), Err(ReceiptError::Descriptor(_))));

        // Descriptor self-signature broken (epoch changed).
        let mut d = good;
        d.epoch += 1;
        assert!(matches!(r.verify(&d), Err(ReceiptError::Descriptor(_))));

        // A consistent descriptor for a different broker.
        assert_eq!(
            r.verify(identity(3).descriptor()),
            Err(ReceiptError::OperatorMismatch)
        );
    }

    #[test]
    fn chain_hash_commits_to_the_signed_receipt() {
        let id = identity(1);
        let r = sample(&id);
        let mut t = r;
        t.body.seq += 1;
        assert_ne!(r.chain_hash(), id.sign(t.body).chain_hash());
        let mut s = r;
        s.sig.0[0] ^= 1;
        assert_ne!(r.chain_hash(), s.chain_hash());
    }
}
