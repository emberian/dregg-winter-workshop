// SPDX-License-Identifier: AGPL-3.0-or-later
//! Open a forced upload for the candidate custody entry. This prepares
//! advice from the exact inbox bytes. It neither installs the candidate
//! nor makes a decision about an unopened input.

use super::*;
use dsig_solana_wire::bridge_vault::{InboxRecordV3, inbox_payload_hash_v3};
use dsig_solana_wire::keccak::HostKeccak256;
use step::closed::custody::{answered::{advance, DirectoryOpening}, decision::Answer};
use step::closing::directory::Frame;

/// A completed registration and the encrypted record to publish on success.
pub struct Opened {
    pub id: Hash,
    pub answer: Answer,
    pub record: Vec<u8>,
    pub registration: od::Registration,
    pub certificate: Vec<u8>,
}

/// Rebuild pending uploads from the committed prefix. This reference
/// builder uses the full history so a caller cannot substitute an arbitrary
/// missing-parts map. Each prefix includes only the directory's records,
/// in vault order. Other recipients may occupy the gaps in sequence numbers.
///
/// The current slice ends at one completed upload. No preceding part in
/// that slice can itself complete a registration or carry funds. An
/// unsupported slice returns an error, never a refusal for the final part.
pub fn open(
    env: &bound::BoundDirectoryEnv, names: &Names, ledger: &Ledger, before: DirectoryOpening<'_>,
    history: &[(InboxRecordV3, Vec<u8>)], current: &[(InboxRecordV3, Vec<u8>)],
) -> Result<Opened, String> {
    let account = ledger.get(&super::super::account()).and_then(|a| a.as_vk()).ok_or("no directory")?;
    if account.vk != step::wide(&env.key.bound_vk()) || account.commitment != step::wide(&before.frame.commitment())
        || before.directory.commitment() != names.v2.machine.commitment() || home(names.here()) != env.home
        || before.directory.toprf_key() != &env.toprf_key_commit
    {
        return Err("another directory, instance or key".into());
    }
    let mut prior = step::ZERO;
    let mut position = None;
    let mut uploads = Uploads::default();
    let mut take = |r: &InboxRecordV3, body: &[u8]| -> Result<Taken, String> {
        if r.l2_recipient != ledger::ACCOUNT || position.is_some_and(|p| r.seq <= p)
            || inbox_payload_hash_v3(&HostKeccak256, body) != r.payload_hash
        {
            return Err("wrong recipient, order or inbox payload".into());
        }
        position = Some(r.seq);
        uploads.drop_over(r.seq);
        Ok(uploads.take(body, r.seq))
    };
    for (r, body) in history {
        if r.seq >= ledger.inbox { return Err("unconsumed record in history".into()); }
        take(r, body)?;
        prior = advance(prior, std::slice::from_ref(r));
    }
    if prior != before.meta.mail_root { return Err("wrong upload history".into()); }
    let ((last, bytes), parts) = current.split_last().ok_or("missing final part")?;
    for (r, body) in parts {
        if r.seq < ledger.inbox || r.amount != 0 || r.mint != [0; 32] || !matches!(take(r, body)?, Taken::Kept) {
            return Err("a preceding record needs its own answer".into());
        }
        prior = advance(prior, std::slice::from_ref(r));
    }
    if last.seq < ledger.inbox { return Err("upload already consumed".into()); }
    let Taken::Whole(id, payload) = take(last, bytes)? else { return Err("incomplete upload".into()) };
    let op = Op::decode(&payload)?;
    if op.encode() != payload { return Err("non-canonical operation".into()); }
    let Op::Register { record, signature, attestation, lease_payment: None } = op else {
        return Err("expected a registration without a second payer".into());
    };
    let raw = hex::decode(record).map_err(err)?;
    let header = header(&raw)?;
    let registration = registration(names.here(), &raw)?;
    let state = &names.v2;
    let existing = state.machine.entry_raw(&registration.name_key);
    let replacement = registration.mode == od::Mode::GlobalHandle && header.record_seq > 1
        && existing.is_some_and(|e| e.seq.checked_add(1) == Some(header.record_seq)
            && state.machine.is_lapsed_global(e, env.lease.grace_slots));
    if replacement {
        if !state.records.iter().any(|b| super::header(b).is_ok_and(|h| h.name_key == registration.name_key && h.slot_idx == header.slot_idx)) {
            return Err("replacement changes its record slot".into());
        }
    } else if header.record_seq != 1 || (!state.machine.is_taken_for_registration(&registration.name_key, registration.mode, env.lease.grace_slots)
        && !header.slot_idx.checked_sub(state.next_slot).is_some_and(|n| n <= AHEAD))
    {
        return Err("not a registration in the permitted record slots".into());
    }
    let cert = certificate(&registration, &registration_message(names.here(), &raw), &signature, attestation.as_deref())?;
    let judge = od::NotarylessJudge::with_lease_and_roster(env.home, env.lease, state.receipt_roster()?);
    let mut answer = Answer::decoded(before, env.pins, env.descs.cred_desc.digest(), &judge, last, &registration, &cert).map_err(err)?;
    answer.meta.mail_root = advance(prior, std::slice::from_ref(last));
    answer.frame.directory = Frame::directory_leaf(&answer.directory, answer.meta.commitment());
    Ok(Opened { id, answer, record: raw, registration, certificate: cert })
}
