//! Offline fixture replay, no chain-state authentication. Only accept these pinned
//! tables. The test vectors do not carry validator registration histories.
use agave_bls_cert_verify::cert_verify::verify_certificate;
use agave_votor_messages::{
    certificate::CertificateType, consensus_message::Block, stake::NonZeroStake,
    unverified_vote_message::UnverifiedCertificate,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_bls_signatures::{
    pubkey::{PopVerified, PubkeyAffine},
    signature::AsSignatureAffine,
    PubkeyCompressed, Signature, SignatureCompressed,
};
use solana_hash::Hash;
use std::{collections::HashSet, io};

// First table is synthetic. Remaining tables are archived mainnet snapshots.
// Digest domain and representation are specific to solana-thin 0.2.0.
const CASES: [(u64, &str, usize); 4] = [
    (
        1064,
        "db6400afececca75d14e2b9670f4b2f4e4377819d3fef30fbe9da2fc618fb852",
        13,
    ),
    (
        1095,
        "0692eac18df0abf9d69df07d9b54b45fb364bde3597ddf26ed6d8a9dd4f62426",
        1,
    ),
    (
        1096,
        "87318834564a8a118f5377ac93a24955d914ddc4aa91665a4acbb49e49d93a68",
        4,
    ),
    (
        1097,
        "f546d44b5bca3e465839870dde98ca0bc1116ec4baba637f044c456dffd4c9b3",
        4,
    ),
];

fn bytes(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

struct Fixture {
    epoch: u64,
    total: NonZeroStake,
    ranks: Vec<(NonZeroStake, PopVerified<PubkeyAffine>)>,
}

impl Fixture {
    fn load(doc: &Value, epoch: u64, pin: &str) -> Self {
        assert_eq!(doc["epoch"], epoch);
        assert_eq!(doc["shred_version"], 50093);
        let raw = bytes(&doc["validator_set"]);
        let digest = Sha256::new()
            .chain_update(b"solana-thin/validator-set/v1")
            .chain_update(&raw)
            .finalize();
        assert_eq!(hex::encode(digest), pin, "unexpected rank table");
        let count = u32::from_le_bytes(raw[..4].try_into().unwrap()) as usize;
        assert!((1..=2000).contains(&count) && raw.len() == 4 + count * 56);
        let mut seen = HashSet::new();
        let mut total = 0u64;
        let mut ranks = Vec::new();
        for row in raw[4..].as_chunks::<56>().0 {
            let pk = PubkeyCompressed(row[..48].try_into().unwrap());
            assert!(seen.insert(pk));
            let key = PubkeyAffine::try_from(pk).unwrap();
            let weight = u64::from_le_bytes(row[48..].try_into().unwrap());
            total = total.checked_add(weight).unwrap();
            // SAFETY: Only these fixed test sets are in scope. We assume possession
            // at registration, as the bank does when loading its epoch snapshot.
            let verified = unsafe { PopVerified::new_unchecked(key) };
            ranks.push((NonZeroStake::new(weight).unwrap(), verified));
        }
        Self {
            epoch,
            total: NonZeroStake::new(total).unwrap(),
            ranks,
        }
    }

    fn aggregate(&self, cert_type: CertificateType, agg: &Value) -> bool {
        let signature = SignatureCompressed(bytes(&agg["signature"]).try_into().unwrap());
        let Ok(point) = signature.try_as_affine() else {
            return false;
        };
        let cert = UnverifiedCertificate {
            cert_type,
            signature: Signature::from(point),
            bitmap: bytes(&agg["bitmap"]),
            shred_version: 50093,
        };
        // Cross-check the actual Agave wire against this note's byte statement.
        let mut payload = match cert_type {
            CertificateType::Finalize(_) => vec![2],
            CertificateType::Notarize(_) | CertificateType::FinalizeFast(_) => vec![1],
            _ => unreachable!(),
        };
        payload.extend(cert_type.slot().to_le_bytes());
        if let CertificateType::Notarize(b) | CertificateType::FinalizeFast(b) = cert_type {
            payload.extend(b.block_id.as_bytes());
        }
        payload.extend(cert.shred_version.to_le_bytes());
        assert_eq!(cert.get_vote_payload(), (payload, None));
        verify_certificate(
            cert,
            self.ranks.len(),
            self.total,
            |i| self.ranks.get(i).copied(),
            None,
        )
        .is_ok()
    }

    fn check(&self, block: Block, c: &Value) -> bool {
        // The archived slots are post-warmup, 432000 slots/epoch.
        if block.slot / 432_000 != self.epoch {
            return false;
        }
        match c["kind"].as_str() {
            Some("slow") => {
                self.aggregate(CertificateType::Notarize(block), &c["notar"])
                    && self.aggregate(CertificateType::Finalize(block.slot), &c["finalize"])
            }
            Some("fast") => self.aggregate(CertificateType::FinalizeFast(block), &c["notar"]),
            None if self.epoch != 1064 => self.aggregate(CertificateType::FinalizeFast(block), c),
            _ => false,
        }
    }
}

fn main() {
    let docs: Vec<Value> = serde_json::from_reader(io::stdin()).unwrap();
    assert_eq!(docs.len(), CASES.len());
    for (doc, (epoch, pin, n)) in docs.iter().zip(CASES) {
        let fixture = Fixture::load(doc, epoch, pin);
        let certs = doc["certificates"].as_array().unwrap();
        assert_eq!(certs.len(), n);
        for c in certs {
            let id: [u8; 32] = bytes(&c["block_id"]).try_into().unwrap();
            let block = Block {
                slot: c["slot"].as_u64().unwrap(),
                block_id: Hash::new_from_array(id).into(),
            };
            let accepted = fixture.check(block, c);
            if epoch == 1064 {
                assert_eq!(
                    accepted,
                    c["agave_accepts"].as_bool().unwrap(),
                    "{}",
                    c["name"]
                );
            } else {
                assert!(accepted);
                assert!(!fixture.check(
                    Block {
                        block_id: Hash::default().into(),
                        ..block
                    },
                    c
                ));
                println!(
                    "{}",
                    json!({
                        "epoch": epoch, "slot": block.slot, "block_id": hex::encode(id),
                        "ranks": fixture.ranks.len(), "total": fixture.total.get(),
                        "shred_version": 50093
                    })
                );
            }
        }
        if epoch == 1064 {
            eprintln!("{n} synthetic Agave verdicts matched");
        }
    }
}
