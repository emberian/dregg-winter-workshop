// SPDX-License-Identifier: AGPL-3.0-or-later
//! Payer consent, designated time evidence and the deputy's durable records.
//!
//! The caller holds the exclusive operator lease while installing a fence or
//! releasing a voucher. An unfinished install may strand a private draft, but
//! the wallet must never acknowledge a dispatch before both writes return.
//! The policy consumes authenticated facts. It alone decides whether this is
//! a live exercise, a receipt read, or a refusal.
use crate::{
    capture::{Authorization, Reply, Request},
    eth::{self, Address, Bank, Lease, Word},
};
use anyhow::{ensure, Result};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, DirBuilder, File},
    io::{ErrorKind, Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::Path,
};

const GRANT: &[u8] = b"DWW/R1/conditional-payer/v1";
const RECEIVED: &[u8] = b"DWW/R1/conditional-observation/v1";
const SMALL: usize = 16 << 10;
const RECORD: usize = 16 << 20;

fn hash(data: &[u8]) -> Word {
    Sha256::digest(data).into()
}

mod fixed {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer, const N: usize>(
        value: &[u8; N],
        encoder: S,
    ) -> Result<S::Ok, S::Error> {
        encoder.serialize_str(&hex::encode(value))
    }

    pub fn deserialize<'de, D: Deserializer<'de>, const N: usize>(
        decoder: D,
    ) -> Result<[u8; N], D::Error> {
        let mut value = [0; N];
        hex::decode_to_slice(String::deserialize(decoder)?, &mut value)
            .map_err(serde::de::Error::custom)?;
        Ok(value)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub channel: Word,
    pub session: Word,
    pub job: Word,
    #[serde(with = "fixed")]
    pub worker_ed448: [u8; 57],
    pub mldsa44_pin: Word,
    pub observer: Word,
    pub deadline: u64,
}

// Freeze the economic identity at admission. Payment and refund state can
// change while the holder is away. A re-opened channel can have different
// tick and expiry terms even though it has the same channel digest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Terms {
    chain: u64,
    contract: Address,
    worker: Address,
    payer: Address,
    owner: Word,
    model: Word,
    scope: Word,
    root: Word,
    ticks: u64,
    price: u64,
    expiry: u64,
}

impl Terms {
    fn from_lease(bank: &Bank, lease: &Lease) -> Self {
        Self {
            chain: bank.chain,
            contract: bank.contract,
            worker: bank.worker,
            payer: lease.payer,
            owner: bank.owner,
            model: bank.model,
            scope: lease.scope,
            root: lease.root,
            ticks: lease.ticks,
            price: bank.price,
            expiry: lease.expiry,
        }
    }
}

/// Worker-visible authorization. Only the separate custody file contains
/// the voucher. The observer key names the party trusted to attest arrival.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mandate {
    pub context: Context,
    pub request: Word,
    pub prefix: Word,
    pub tick: u64,
    pub voucher_digest: Word,
    terms: Terms,
    #[serde(with = "fixed")]
    signature: [u8; 65],
}

impl Mandate {
    // Domain and fixed widths, independent of JSON field ordering.
    fn message(&self) -> Vec<u8> {
        let c = &self.context;
        let t = &self.terms;
        [
            GRANT,
            &t.chain.to_le_bytes(),
            &t.contract,
            &t.worker,
            &t.payer,
            &t.owner,
            &t.model,
            &t.scope,
            &t.root,
            &t.ticks.to_le_bytes(),
            &t.price.to_le_bytes(),
            &t.expiry.to_le_bytes(),
            &c.channel,
            &c.session,
            &c.job,
            &c.worker_ed448,
            &c.mldsa44_pin,
            &c.observer,
            &c.deadline.to_le_bytes(),
            &self.request,
            &self.prefix,
            &self.tick.to_le_bytes(),
            &self.voucher_digest,
        ]
        .concat()
    }

    pub fn id(&self) -> Word {
        hash(&self.message())
    }

    fn authenticate(&self, bank: &Bank, lease: &Lease, channel: &Word) -> Result<()> {
        self.matches_lease(&Terms::from_lease(bank, lease), channel)
    }

    fn matches_lease(&self, terms: &Terms, channel: &Word) -> Result<()> {
        ensure!(
            &self.context.channel == channel
                && eth::keccak(&[terms.scope, terms.root].concat()) == *channel,
            "wrong mandate channel"
        );
        ensure!(&self.terms == terms, "lease terms changed");
        // Match Conditional.Shape before acknowledging any dispatch.
        // A strict gap preserves a window for the previously earned tick.
        ensure!(
            self.context.deadline.saturating_add(crate::program::SUBMIT_MARGIN) < terms.expiry
                && self.context.deadline > 0,
            "no collection window after decision deadline"
        );
        ensure!(
            matches!(self.tick, 1 | 2) && self.tick <= terms.ticks,
            "invalid cumulative tick"
        );
        ensure!(
            eth::recover_message(&self.message(), &self.signature)? == terms.payer,
            "wrong payer authorization"
        );
        Ok(())
    }

    fn matches_request(&self, request: &Request) -> Result<()> {
        ensure!(
            request.channel()? == self.context.channel && request.digest()? == self.request,
            "request differs from mandate"
        );
        ensure!(
            self.tick.checked_mul(24) == Some(request.seq),
            "wrong group charge"
        );
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Custody {
    mandate: Mandate,
    #[serde(with = "fixed")]
    voucher: [u8; 108],
}

fn private_dir(path: &Path) -> Result<()> {
    let dir = fs::symlink_metadata(path)?;
    ensure!(
        dir.is_dir() && dir.mode() & 0o077 == 0,
        "private directory required"
    );
    Ok(())
}

fn create_private(path: &Path) -> Result<()> {
    // Include the parent entry in the durability boundary when the caller
    // first uses a new custody branch.
    match fs::symlink_metadata(path) {
        Ok(_) => private_dir(path),
        Err(e) if e.kind() == ErrorKind::NotFound => {
            let parent = path
                .parent()
                .ok_or_else(|| anyhow::anyhow!("missing parent"))?;
            if !parent.as_os_str().is_empty() && !parent.try_exists()? {
                create_private(parent)?;
            }
            DirBuilder::new().mode(0o700).create(path)?;
            File::open(if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            })?
            .sync_all()?;
            private_dir(path)
        }
        Err(e) => Err(e.into()),
    }
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let stat = fs::symlink_metadata(path)?;
    ensure!(
        stat.is_file() && stat.len() <= limit as u64,
        "bad record shape"
    );
    let mut data = Vec::new();
    File::open(path)?
        .take(limit as u64 + 1)
        .read_to_end(&mut data)?;
    ensure!(data.len() <= limit, "oversize record");
    Ok(data)
}

fn json<T: DeserializeOwned>(dir: &Path, name: &str, limit: usize) -> Result<T> {
    Ok(serde_json::from_slice(&read(&dir.join(name), limit)?)?)
}

fn immutable<T: Serialize>(dir: &Path, name: &str, value: &T) -> Result<()> {
    let bytes = serde_json::to_vec(value)?;
    ensure!(bytes.len() <= RECORD, "oversize publication");
    let path = dir.join(name);
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    temp.write_all(&bytes)?;
    temp.as_file().sync_all()?;
    match temp.persist_noclobber(&path) {
        Ok(_) => (),
        Err(e) if e.error.kind() == ErrorKind::AlreadyExists => {
            ensure!(read(&path, bytes.len())? == bytes, "conflicting {name}");
        }
        Err(e) => return Err(e.error.into()),
    }
    File::open(dir)?.sync_all()?;
    Ok(())
}

fn channel_dir(path: &Path, channel: &Word) -> Result<()> {
    private_dir(path)?;
    ensure!(
        path.file_name().and_then(|s| s.to_str()) == Some(hex::encode(channel).as_str()),
        "wrong lease directory"
    );
    Ok(())
}

/// A successful return is the wallet's permission to acknowledge exactly
/// this pending request. It grants no right to pay without a verified answer.
#[allow(clippy::too_many_arguments)]
pub fn arm(
    custody: &Path,
    worker: &Path,
    bank: &Bank,
    lease: &Lease,
    context: &Context,
    payer_key: &Word,
    auth: &Authorization,
    now: u64,
) -> Result<Mandate> {
    channel_dir(worker, &context.channel)?;
    ensure!(
        !lease.closed && !lease.refunded && lease.paid == 0 && now < context.deadline,
        "inactive lease or mandate"
    );
    ensure!(
        context.worker_ed448 != [0; 57]
            && context.job != [0; 32]
            && context.mldsa44_pin != [0; 32]
            && context.session != [0; 32]
            && !VerifyingKey::from_bytes(&context.observer)?.is_weak(),
        "missing buyer pins"
    );
    ensure!(
        eth::address(payer_key)? == lease.payer,
        "wrong funding account"
    );
    let request = Request::parse(&auth.request)?;
    let tick = u64::from(auth.tick);
    lease.verify(&auth.voucher, tick, &bank.owner)?;
    let mut mandate = Mandate {
        context: context.clone(),
        request: hash(&auth.request),
        prefix: auth.prefix,
        tick,
        voucher_digest: hash(&auth.voucher),
        terms: Terms::from_lease(bank, lease),
        signature: [0; 65],
    };
    mandate.matches_request(&request)?;
    // Serialize the last credit/selection check and both publications
    // with the worker's own signing decision on this channel.
    let guard = File::open(worker)?;
    guard.lock()?;
    // The buyer may have run 47 projections since checking funding. The
    // channel alone does not pin the tick cap and expiry after a reorg.
    let (stamp, _) = bank.pin()?;
    ensure!(
        stamp < context.deadline && bank.lease(&context.channel)? == *lease,
        "lease changed before authorization"
    );
    let credit = read(&worker.join("credit"), 33)?;
    ensure!(
        credit.len() == 33 && credit[..32] == context.channel && u64::from(credit[32]) + 1 == tick,
        "credit changed before admission"
    );
    ensure!(
        !worker.join("claim.json").try_exists()?,
        "claim already selected"
    );
    if tick > 1 {
        lease.verify(&read(&worker.join("earned"), 108)?, tick - 1, &bank.owner)?;
    } else {
        ensure!(
            !worker.join("earned").try_exists()?,
            "earned tick already present"
        );
    }
    mandate.signature = eth::sign_message(payer_key, &mandate.message())?;
    mandate.authenticate(bank, lease, &context.channel)?;
    create_private(custody)?;
    channel_dir(custody, &context.channel)?;
    ensure!(
        custody.canonicalize()? != worker.canonicalize()?,
        "custody overlaps worker"
    );
    immutable(
        custody,
        "mandate.json",
        &Custody {
            mandate: mandate.clone(),
            voucher: auth.voucher,
        },
    )?;
    immutable(worker, "conditional.json", &mandate)?;
    Ok(mandate)
}

/// The cold worker authenticates the pending claim before comparing ticks.
/// The higher-level collection policy decides how the fence applies.
pub fn fence(worker: &Path, bank: &Bank, lease: &Lease, channel: &Word) -> Result<Option<Mandate>> {
    channel_dir(worker, channel)?;
    if !worker.join("conditional.json").try_exists()? {
        return Ok(None);
    }
    let m: Mandate = json(worker, "conditional.json", SMALL)?;
    m.authenticate(bank, lease, channel)?;
    Ok(Some(m))
}

pub fn load(
    custody: &Path,
    worker: &Path,
    bank: &Bank,
    lease: &Lease,
    channel: &Word,
) -> Result<Mandate> {
    channel_dir(custody, channel)?;
    let m = fence(worker, bank, lease, channel)?.ok_or_else(|| anyhow::anyhow!("missing fence"))?;
    let saved: Custody = json(custody, "mandate.json", SMALL)?;
    ensure!(
        saved.mandate == m && hash(&saved.voucher) == m.voucher_digest,
        "custody mismatch"
    );
    lease.verify(&saved.voucher, m.tick, &bank.owner)?;
    Ok(m)
}

/// This observer is designated by the payer. Its signature authenticates
/// the report, while the choice of a reliable clock is an external premise.
pub fn observer_public(seed: &Word) -> Word {
    SigningKey::from_bytes(seed).verifying_key().to_bytes()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    pub observed: u64,
    #[serde(with = "fixed")]
    signature: [u8; 64],
}

impl Observation {
    fn message(m: &Mandate, reply: &Reply, observed: u64) -> Result<Vec<u8>> {
        ensure!(
            Some(reply.seq) == m.tick.checked_mul(24) && reply.receipt_wire_hex.len() == 2 * 4135,
            "unexpected signed answer"
        );
        Ok([
            RECEIVED,
            &m.id(),
            &hash(&reply.response()?),
            &hash(&hex::decode(&reply.receipt_wire_hex)?),
            &observed.to_le_bytes(),
        ]
        .concat())
    }

    pub fn sign(m: &Mandate, reply: &Reply, seed: &Word, observed: u64) -> Result<Self> {
        let bytes = Self::message(m, reply, observed)?;
        Ok(Self {
            observed,
            signature: SigningKey::from_bytes(seed).sign(&bytes).to_bytes(),
        })
    }

    pub fn read(capture: &Path) -> Result<Self> {
        json(capture, "observation.json", SMALL)
    }

    fn verify(&self, m: &Mandate, reply: &Reply, now: u64) -> Result<()> {
        ensure!(
            self.observed > 0
                && self.observed <= now.saturating_add(60)
                && self.observed < m.context.deadline,
            "observation outside permitted window"
        );
        let key = VerifyingKey::from_bytes(&m.context.observer)?;
        key.verify_strict(
            &Self::message(m, reply, self.observed)?,
            &Signature::from_bytes(&self.signature),
        )?;
        Ok(())
    }
}

pub fn observe(
    capture: &Path,
    m: &Mandate,
    observer_seed: &Word,
    reply: &Reply,
    observed: u64,
) -> Result<Observation> {
    private_dir(capture)?;
    let stamp = Observation::sign(m, reply, observer_seed, observed)?;
    stamp.verify(m, reply, observed)?;
    immutable(capture, "observation.json", &stamp)?;
    Ok(stamp)
}

/// Bind the exact admitted request and timed response. The independent
/// node verifier must still check the buyer and worker signatures and
/// recompute the arithmetic for those same bytes.
pub fn check(
    m: &Mandate,
    request: &Request,
    reply: &Reply,
    stamp: &Observation,
    now: u64,
) -> Result<()> {
    m.matches_request(request)?;
    let qauth = request.qauth()?;
    ensure!(
        u64::from_le_bytes(qauth[104..112].try_into()?) <= stamp.observed,
        "response predates query"
    );
    stamp.verify(m, reply, now)
}

pub fn retain(custody: &Path, request: &Request, reply: &Reply, stamp: &Observation) -> Result<()> {
    private_dir(custody)?;
    immutable(custody, "request.json", request)?;
    immutable(custody, "receipt.json", reply)?;
    immutable(custody, "observation.json", stamp)
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Release {
    mandate: Word,
    answer: Word,
    receipt: Word,
    observed: u64,
}

/// Reopen from custody before publication. This catches a crash before
/// all evidence was durable and refuses any replacement on readback.
fn reopen(custody: &Path, m: &Mandate, reply: &Reply) -> Result<(Release, [u8; 108])> {
    channel_dir(custody, &m.context.channel)?;
    let saved: Custody = json(custody, "mandate.json", SMALL)?;
    ensure!(
        saved.mandate == *m && hash(&saved.voucher) == m.voucher_digest,
        "retained mandate mismatch"
    );
    let req: Request = json(custody, "request.json", RECORD)?;
    let stored: Reply = json(custody, "receipt.json", RECORD)?;
    let receipt = hex::decode(&stored.receipt_wire_hex)?;
    let stamp = Observation::read(custody)?;
    ensure!(stored == *reply, "retained reply mismatch");
    // The live clock and original observation freshness are verified by
    // check() before the decision. Here we reauthenticate the archived
    // signature without manufacturing a new observation.
    m.matches_request(&req)?;
    let key = VerifyingKey::from_bytes(&m.context.observer)?;
    key.verify_strict(
        &Observation::message(m, &stored, stamp.observed)?,
        &Signature::from_bytes(&stamp.signature),
    )?;
    Ok((
        Release {
            mandate: m.id(),
            answer: hash(&stored.response()?),
            receipt: hash(&receipt),
            observed: stamp.observed,
        },
        saved.voucher,
    ))
}

/// The policy's release effect, invoked only for an authorized live exercise.
/// Never reveal the voucher until this publication has been synced.
pub(crate) fn record_release(custody: &Path, m: &Mandate, reply: &Reply) -> Result<[u8; 108]> {
    let (release, voucher) = reopen(custody, m, reply)?;
    immutable(custody, "released.json", &release)?;
    Ok(voucher)
}

/// Receipt recovery reads an existing decision. It cannot create one.
pub(crate) fn released(custody: &Path, m: &Mandate, reply: &Reply) -> Result<[u8; 108]> {
    let (expected, voucher) = reopen(custody, m, reply)?;
    ensure!(
        json::<Release>(custody, "released.json", SMALL)? == expected,
        "different release"
    );
    Ok(voucher)
}

#[cfg(test)]
mod tests {
    use super::*;

    // No worker acceptance is inferred in these tests. They exercise
    // signed payer and observer bindings; the model verifier is separate.
    fn sample() -> Result<(Mandate, Request, Reply, [u8; 108])> {
        let terms = Terms {
            chain: 31337,
            contract: [1; 20],
            worker: [2; 20],
            payer: eth::address(&[3; 32])?,
            owner: [4; 32],
            model: [5; 32],
            scope: [6; 32],
            root: [7; 32],
            ticks: 4,
            price: 91,
            expiry: 1200,
        };
        let channel = eth::keccak(&[terms.scope, terms.root].concat());
        let mut qauth = [0; 291];
        qauth[..32].copy_from_slice(&channel);
        qauth[32..40].copy_from_slice(&24u64.to_le_bytes());
        qauth[104..112].copy_from_slice(&500u64.to_le_bytes());
        let mut query = 23u64.to_le_bytes().to_vec();
        for n in [1u32, 2048, 2048, 2048] {
            query.extend(n.to_le_bytes());
        }
        query.resize(24 + 2048 * 58 / 8, 0);
        let req = Request {
            seq: 24,
            qauth_wire_hex: hex::encode(qauth),
            query_wire_hex: hex::encode(query),
            ksk_wire_hex: "00".repeat(118784),
        };
        let mut response = 1u32.to_le_bytes().to_vec();
        response.extend(2048u32.to_le_bytes());
        response.resize(40 + 2048 * 58 / 8, 0);
        let reply = Reply {
            seq: 24,
            response_wire_hex: hex::encode(response),
            receipt_wire_hex: "11".repeat(4135),
        };
        let voucher = [8; 108];
        let mut m = Mandate {
            context: Context {
                channel,
                session: [9; 32],
                job: [10; 32],
                worker_ed448: [11; 57],
                mldsa44_pin: [12; 32],
                observer: observer_public(&[13; 32]),
                deadline: 1100,
            },
            terms,
            request: req.digest()?,
            prefix: [14; 32],
            tick: 1,
            voucher_digest: hash(&voucher),
            signature: [0; 65],
        };
        m.signature = eth::sign_message(&[3; 32], &m.message())?;
        Ok((m, req, reply, voucher))
    }

    #[test]
    fn same_channel_new_terms_and_genuine_alternate_mandate() -> Result<()> {
        let (m, request, reply, _) = sample()?;
        let channel = m.context.channel;
        m.matches_lease(&m.terms, &channel)?;
        let mut terms = m.terms.clone();
        terms.expiry += 1;
        assert!(m.matches_lease(&terms, &channel).is_err());
        let mut no_gap = m.clone();
        no_gap.context.deadline = m.terms.expiry;
        no_gap.signature = eth::sign_message(&[3; 32], &no_gap.message())?;
        assert!(no_gap.matches_lease(&m.terms, &channel).is_err());
        let mut unsupported = m.clone();
        unsupported.tick = 3;
        unsupported.signature = eth::sign_message(&[3; 32], &unsupported.message())?;
        assert!(unsupported.matches_lease(&m.terms, &channel).is_err());
        let stamp = Observation::sign(&m, &reply, &[13; 32], 515)?;
        check(&m, &request, &reply, &stamp, 1000)?;
        let mut alternate = m.clone();
        alternate.prefix = [21; 32];
        assert!(alternate.matches_lease(&m.terms, &channel).is_err());
        alternate.signature = eth::sign_message(&[3; 32], &alternate.message())?;
        alternate.matches_lease(&m.terms, &channel)?;
        assert!(check(&alternate, &request, &reply, &stamp, 1000).is_err());
        alternate.tick = 2;
        alternate.signature = eth::sign_message(&[3; 32], &alternate.message())?;
        alternate.matches_lease(&m.terms, &channel)?;
        assert!(alternate.matches_request(&request).is_err());
        let wrong = Observation::sign(&m, &reply, &[23; 32], 515)?;
        assert!(check(&m, &request, &reply, &wrong, 1000).is_err());
        let late = Observation::sign(&m, &reply, &[13; 32], 1100)?;
        assert!(check(&m, &request, &reply, &late, 1300).is_err());
        let early = Observation::sign(&m, &reply, &[13; 32], 499)?;
        assert!(check(&m, &request, &reply, &early, 500).is_err());
        Ok(())
    }

    #[test]
    fn readback_before_release_and_retry_after_loss() -> Result<()> {
        let (m, request, reply, voucher) = sample()?;
        let root = tempfile::tempdir()?;
        let dir = root.path().join(hex::encode(m.context.channel));
        create_private(&dir)?;
        immutable(
            &dir,
            "mandate.json",
            &Custody {
                mandate: m.clone(),
                voucher,
            },
        )?;
        let stamp = Observation::sign(&m, &reply, &[13; 32], 515)?;
        immutable(&dir, "request.json", &request)?;
        immutable(&dir, "receipt.json", &reply)?;
        assert!(record_release(&dir, &m, &reply).is_err());
        assert!(!dir.join("released.json").try_exists()?);
        retain(&dir, &request, &reply, &stamp)?;
        assert!(released(&dir, &m, &reply).is_err());
        assert!(!dir.join("released.json").try_exists()?);
        assert_eq!(record_release(&dir, &m, &reply)?, voucher);
        let mut changed = reply.clone();
        changed.receipt_wire_hex = "ab".repeat(4135);
        assert!(retain(&dir, &request, &changed, &stamp).is_err());
        assert!(released(&dir, &m, &changed).is_err());
        assert_eq!(record_release(&dir, &m, &reply)?, voucher);
        let saved = Observation::read(&dir)?;
        assert_eq!(saved, stamp);
        assert_eq!(released(&dir, &m, &reply)?, voucher);
        Ok(())
    }
}
