//! Offline Votor epoch controls. The schedule and enrolled keys come from the receiver.
use agave_bls_cert_verify::cert_verify::{verify_certificate, Error};
use agave_votor_messages::{
    certificate::CertificateType, consensus_message::Block, stake::NonZeroStake,
    unverified_vote_message::UnverifiedCertificate, vote::Vote, wire::get_vote_payload_to_sign,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_bls_signatures::{
    pubkey::{PopVerified, PubkeyAffine},
    signature::AsSignatureAffine,
    Keypair, ProofOfPossessionCompressed, PubkeyCompressed, Signature, SignatureCompressed,
    SignatureProjective, VerifyPop,
};
use solana_hash::Hash;
use std::{collections::HashSet, env, fs, process::ExitCode};

// The one separately captured local validator in ../boundary.json. Its
// historical enrollment, including verification of possession, is trusted.
const CAPTURED: &str = "a0d577be317cb7fc4c7295214f3b2226e9be7077e6fcf960a69f319a17c50a468c221e153abaf8545d0e5ae36ee0a2d8";

fn fixed<const N: usize>(v: &Value) -> Option<[u8; N]> {
    hex::decode(v.as_str()?).ok()?.try_into().ok()
}

fn block(slot: u64, id: [u8; 32]) -> Block {
    Block {
        slot,
        block_id: Hash::new_from_array(id).into(),
    }
}

type Rank = (NonZeroStake, PopVerified<PubkeyAffine>);

fn prefix(account: &[u8; 32]) -> [u8; 41] {
    // solana-bls-signatures appends the compressed key before hashing.
    let mut message = [0; 41];
    message[..9].copy_from_slice(b"ALPENGLOW");
    message[9..].copy_from_slice(account);
    message
}

struct Schedule {
    version: u16,
    width: u64,
    first: u64,
    sets: Vec<(NonZeroStake, Vec<Rank>)>,
}

impl Schedule {
    fn load(doc: &Value) -> Option<Self> {
        let version = u16::try_from(doc["version"].as_u64()?).ok()?;
        let width = doc["slots_per_epoch"].as_u64()?;
        let first = doc["first_epoch"].as_u64()?;
        let keys = doc["keys"].as_array()?;
        let tables = doc["tables"].as_array()?;
        if width == 0 || !(1..=2000).contains(&keys.len()) || tables.is_empty() {
            return None;
        }
        let mut enrolled = Vec::new();
        let mut seen = HashSet::new();
        let mut accounts = HashSet::new();
        for (i, key) in keys.iter().enumerate() {
            let bytes = fixed(key)?;
            if !seen.insert(bytes) {
                return None;
            }
            let pk = PubkeyAffine::try_from(PubkeyCompressed(bytes)).ok()?;
            let key =
                if doc.get("vote_accounts").is_some() || doc.get("account_bound_pops").is_some() {
                    let votes = doc["vote_accounts"].as_array()?;
                    let proofs = doc["account_bound_pops"].as_array()?;
                    if votes.len() != keys.len() || proofs.len() != keys.len() {
                        return None;
                    }
                    let account = fixed(&votes[i])?;
                    if !accounts.insert(account) {
                        return None;
                    }
                    let proof = ProofOfPossessionCompressed(fixed(&proofs[i])?);
                    pk.verify_and_wrap_pop(&proof, Some(&prefix(&account)))
                        .ok()?
                } else if keys.len() == 1 && version == 19904 && width == 32 && key == CAPTURED {
                    // SAFETY: the sole-voter historical control requires a receiver-
                    // enrolled key, including possession verified at registration.
                    unsafe { PopVerified::new_unchecked(pk) }
                } else {
                    return None;
                };
            enrolled.push((bytes, key));
        }
        let mut sets = Vec::new();
        for table in tables {
            let weights = table.as_array()?;
            if weights.len() != enrolled.len() {
                return None;
            }
            let mut rows = Vec::new();
            let mut total = 0u64;
            for (weight, (bytes, pk)) in weights.iter().zip(&enrolled) {
                let w = weight.as_u64()?;
                total = total.checked_add(w)?;
                rows.push((std::cmp::Reverse(w), *bytes, NonZeroStake::new(w)?, *pk));
            }
            rows.sort_by_key(|row| (row.0, row.1));
            sets.push((
                NonZeroStake::new(total)?,
                rows.into_iter().map(|r| (r.2, r.3)).collect(),
            ));
        }
        Some(Self {
            version,
            width,
            first,
            sets,
        })
    }

    fn by_epoch(&self, c: &Value, epoch: u64) -> Option<Result<(), Error>> {
        let offset = usize::try_from(epoch.checked_sub(self.first)?).ok()?;
        let (total, ranks) = self.sets.get(offset)?;
        let signature = SignatureCompressed(fixed(&c["signature"])?);
        let cert = UnverifiedCertificate {
            cert_type: CertificateType::FinalizeFast(block(
                c["slot"].as_u64()?,
                fixed(&c["block"])?,
            )),
            signature: Signature::from(signature.try_as_affine().ok()?),
            bitmap: hex::decode(c["bitmap"].as_str()?).ok()?,
            shred_version: self.version,
        };
        Some(
            verify_certificate(cert, ranks.len(), *total, |i| ranks.get(i).copied(), None)
                .map(|_| ()),
        )
    }

    fn verify(&self, cert: &Value) -> Option<Result<(), Error>> {
        self.by_epoch(cert, cert["slot"].as_u64()? / self.width)
    }
}

fn generate() -> Value {
    // Fixed test inputs, not validator identities. Two distinct targets, one
    // vote aggregate per target, each checked against both schedules.
    let signers: Vec<_> = (1..=3u8)
        .map(|i| Keypair::derive(&[i; 32]).unwrap())
        .collect();
    let keys: Vec<_> = signers
        .iter()
        .map(|k| hex::encode(PubkeyCompressed::from(*k.public).0))
        .collect();
    let accounts: Vec<_> = (1..=3u8).map(|i| [i + 10; 32]).collect();
    let votes: Vec<_> = accounts.iter().map(hex::encode).collect();
    let pops: Vec<_> = signers
        .iter()
        .zip(&accounts)
        .map(|(k, a)| {
            hex::encode(
                ProofOfPossessionCompressed::from(k.proof_of_possession(Some(&prefix(a)))).0,
            )
        })
        .collect();
    let version = 50093u16;
    let mut doc = json!({"version":version, "slots_per_epoch":32, "first_epoch":1,
        "keys":keys, "account_bound_pops":pops, "vote_accounts":votes,
        "tables":[[50,30,20],[49,30,21]]});
    let schedule = Schedule::load(&doc).unwrap();
    let mut cases = Vec::new();
    for slot in [63u64, 64] {
        let id: [u8; 32] = Sha256::new()
            .chain_update(b"dww/epoch-quorum/v1")
            .chain_update(slot.to_le_bytes())
            .finalize()
            .into();
        let vote = Vote::new_notarization_vote(block(slot, id));
        let payload = get_vote_payload_to_sign(vote, version);
        for count in [2u8, 3] {
            let mut signature = SignatureProjective::identity();
            for key in &signers[..count as usize] {
                signature
                    .aggregate_with(std::iter::once(&key.sign(&payload)))
                    .unwrap();
            }
            let sig = hex::encode(SignatureCompressed::from(signature).0);
            // Agave Base2 encoding of the first count ranks.
            let bitmap = hex::encode([0, count, 0, (1u8 << count) - 1]);
            for epoch in [1, 2] {
                let mut c = json!({"name":format!("target-{slot}-first-{count}-table-{epoch}"),
                    "slot":slot, "carrier":slot+1, "epoch":epoch, "block":hex::encode(id),
                    "signature":sig, "bitmap":bitmap});
                let verdict = schedule.by_epoch(&c, epoch).unwrap();
                let expected = epoch == 1 || count == 3;
                assert_eq!(verdict.is_ok(), expected);
                if !expected {
                    assert!(matches!(verdict, Err(Error::NotEnoughStake { .. })));
                }
                c["accepted"] = json!(expected);
                c["target_accepted"] = json!(schedule.verify(&c).unwrap().is_ok());
                cases.push(c);
            }
        }
    }
    doc["cases"] = json!(cases);
    doc
}

fn load(path: &str) -> Option<Value> {
    serde_json::from_slice(&fs::read(path).ok()?).ok()
}

fn run() -> Option<bool> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [op] if op == "generate" => {
            println!("{}", serde_json::to_string_pretty(&generate()).unwrap());
            Some(true)
        }
        [op, authority, cert, tail @ ..] if op == "verify" => {
            let schedule = Schedule::load(&load(authority)?)?;
            let packet = load(cert)?;
            match tail {
                [] => {}
                [slot, id] => {
                    let requested = slot.parse::<u64>().ok()?;
                    let expected = fixed::<32>(&json!(id))?;
                    if packet["slot"].as_u64()? != requested
                        || fixed::<32>(&packet["block"])? != expected
                    {
                        eprintln!("wrong requested slot or block");
                        return Some(false);
                    }
                }
                _ => return None,
            }
            let verdict = schedule.verify(&packet)?;
            if let Err(e) = &verdict {
                eprintln!("{e}");
            }
            Some(verdict.is_ok())
        }
        _ => None,
    }
}

fn main() -> ExitCode {
    match run() {
        Some(true) => ExitCode::SUCCESS,
        Some(false) => ExitCode::FAILURE,
        None => {
            eprintln!("Malformed or unsupported input. Use generate | verify AUTHORITY_JSON CERT_JSON [SLOT BLOCK_HEX]");
            ExitCode::from(2)
        }
    }
}
