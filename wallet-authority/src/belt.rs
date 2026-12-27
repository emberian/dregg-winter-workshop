// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Std128Jorts device can be a CutTheHash quorum. Its holder and each
//! custodian have independent logs. The checkpoint service lives off their
//! disks and must durably compare-and-set per key and role, including at
//! genesis. A local snapshot alone is insufficient.
//!
//! Deal once, deliver each party only its own state and erase the dealer
//! secret. The holder never needs that secret or the unmasked party shares.
use std::path::PathBuf;

use dregg_belt::cut_the_hash::{self, Holder, Opening, Party, Request, Staged};
use dregg_belt::jorts_keccak::{KeptWal, Profile, PublicKey};
use dregg_belt::{FsBeltWal, LedgerCheckpoint, WalError};
use zeroize::Zeroizing;

use crate::{Authority, Digest, Proof, Refusal};

pub type Log = KeptWal<Box<dyn FnMut(LedgerCheckpoint) -> Result<(), WalError> + Send>>;

/// The keeper must reject a stale predecessor, including a second creation
/// with no predecessor. Return success only after durable acknowledgement.
pub trait Keeper: Send + 'static {
    fn load(&self) -> Result<Option<LedgerCheckpoint>, WalError>;
    fn advance(&mut self, old: Option<LedgerCheckpoint>, new: LedgerCheckpoint) -> Result<(), WalError>;
}

fn latch(e: WalError) -> Refusal {
    Refusal::Latch(format!("Jorts checkpoint: {e:?}"))
}

/// Called separately for the holder and for each party, using a distinct
/// path, MAC key and keeper slot. A missing log is never created on restart.
pub fn log(path: PathBuf, key: [u8; 32], mut keeper: impl Keeper, genesis: bool) -> Result<Log, Refusal> {
    let old = keeper.load().map_err(latch)?;
    let wal = match (genesis, old) {
        (true, None) => FsBeltWal::provision_genesis(path, key),
        (false, Some(floor)) if floor.generation > 0 => FsBeltWal::open_existing_at_least(path, key, floor),
        _ => return Err(Refusal::Latch("missing or reused Jorts checkpoint".into())),
    }.map_err(|e| Refusal::Latch(e.to_string()))?;
    let mut last = wal.checkpoint();
    if old != Some(last) {
        // The only recoverable gap is a crash after fsync and before acknowledgement.
        if old.map_or(0, |v| v.generation).checked_add(1) != Some(last.generation) {
            return Err(latch(WalError::Corrupt));
        }
        keeper.advance(old, last).map_err(latch)?;
    }
    Ok(KeptWal { wal, keep: Box::new(move |next| {
        keeper.advance(Some(last), next)?;
        last = next;
        Ok(())
    }) })
}

/// Holder log first, followed by one log per party in party-number order.
/// No dealer seed is retained in the resulting signer.
pub fn deal(secret: Zeroizing<[u8; 32]>, threshold: u8, leaves: usize, logs: Vec<Log>) -> Result<Staged<Log>, Refusal> {
    let n = u8::try_from(logs.len().saturating_sub(1)).map_err(|_| Refusal::Keys("too many custodians"))?;
    cut_the_hash::stage(Profile::Std128Jorts, &secret, threshold, n, leaves, logs)
        .ok_or(Refusal::Keys("invalid Jorts deal"))
}

pub fn authority(key: &PublicKey) -> Result<Authority, Refusal> {
    if key.profile != Profile::Std128Jorts {
        return Err(Refusal::Keys("expected a Std128Jorts device"));
    }
    let word = |v: &[u8]| v.try_into().map_err(|_| Refusal::Keys("expected 32-byte Jorts seed and root"));
    Ok(Authority::Jorts { seed: word(&key.seed)?, root: word(&key.root)? })
}

/// The full wallet signing digest, including the charter, in a device-specific domain.
pub fn message(signed: &Digest) -> [u8; 32] {
    pqtr_core::keccak(&[b"wallet-authority/jorts/v1", signed])
}

pub fn request(holder: &Holder<Log>, signed: &Digest) -> Result<Request, Refusal> {
    holder.begin(&message(signed)).map_err(|_| Refusal::Approval("no Jorts request"))
}

/// Each party supplies the digest it approved independently of the holder.
pub fn open(party: &mut Party<Log>, signed: &Digest, request: &Request) -> Result<Opening, Refusal> {
    if request.msg != message(signed) {
        return Err(Refusal::Approval("another Jorts turn"));
    }
    party.open(request).map_err(|_| Refusal::Approval("Jorts opening refused"))
}

pub fn finish(holder: &mut Holder<Log>, request: &Request, openings: &[Opening]) -> Result<Proof, Refusal> {
    holder.open_permit(request, openings).map(|s| Proof::Jorts(s.wire))
        .map_err(|_| Refusal::Approval("Jorts quorum refused"))
}
