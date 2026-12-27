// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared by the signing member, the CLI and the browser. The roster pinned for
//! this network attests to finalized account bytes. A certificate on a batch
//! alone cannot attest to later deposits, claims or account closures.

use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use super::{Certificate, certified};

pub type Records = Vec<(u64, Vec<u8>)>;

/// Last 64 payouts and last 35 inbox entries in one getMultipleAccounts
/// including the vault. The old vault continues to show 99 payouts.
#[derive(Debug, PartialEq, Eq)]
pub struct Window {
    pub clean: bool,
    pub settled: u64,
    pub deposits: u64,
    pub first: u64,
    pub inbox_from: u64,
}

pub fn window(data: &[u8]) -> Result<Window, String> {
    if let Some(head) = v::VaultV3::from_bytes(data) {
        if head.consumed_seq > head.inbox_seq {
            return Err("vault consumed more than its inbox".into());
        }
        let (settled, deposits) = (head.batch_seq, head.inbox_seq);
        return Ok(Window { clean: true, settled, deposits, first: settled.saturating_sub(64), inbox_from: deposits.saturating_sub(35) });
    }
    if data.len() != v::VAULT_SPACE || !data.starts_with(v::VAULT_SEED) {
        return Err("unknown vault version".into());
    }
    let read = |i: usize| u64::from_le_bytes(data[i..i + 8].try_into().unwrap());
    let (settled, deposits) = (read(v::V_SEQ), read(v::V_DEPOSITS));
    if read(v::V_INBOX) > deposits {
        return Err("vault consumed more than its deposits".into());
    }
    Ok(Window { clean: false, settled, deposits, first: settled.saturating_sub(99), inbox_from: deposits })
}

/// Empty positions in either contiguous window are closed accounts. Strictly
/// increasing indices and length framing bind those absences as well.
pub fn message(anchor: &v::Handoff, minute: u64, data: &[u8], inbox: &Records, outbox: &Records) -> Result<[u8; 40], String> {
    let w = window(data)?;
    let mut bytes = Vec::new();
    bytes.extend(anchor.to_bytes());
    bytes.extend(minute.to_le_bytes());
    bytes.extend((data.len() as u32).to_le_bytes());
    bytes.extend(data);
    for (is_input, start, end, rows) in [(true, w.inbox_from, w.deposits, inbox), (false, w.first, w.settled, outbox)] {
        if rows.len() > (end - start) as usize {
            return Err("too many snapshot records".into());
        }
        bytes.push(rows.len() as u8);
        let mut next = start;
        for (seq, b) in rows {
            if !(next..end).contains(seq) {
                return Err("snapshot record out of order or outside the window".into());
            }
            next = seq + 1;
            let valid = if is_input {
                v::InboxRecordV3::from_account_bytes(b).is_some_and(|(record, payload)| {
                    record.seq == *seq && record.payload_hash == v::inbox_payload_hash_v3(&HostKeccak256, payload)
                })
            } else if w.clean {
                v::BatchOutboxV3::from_bytes(b).is_some_and(|r| r.exits_count <= v::MAX_EXITS_V3 as u64 && r.claimed_count <= r.exits_count)
            } else {
                b.len() == v::BATCH_LEN && b.starts_with(v::BATCH_SEED)
            };
            if !valid {
                return Err("invalid snapshot account".into());
            }
            bytes.extend(seq.to_le_bytes());
            bytes.extend((b.len() as u32).to_le_bytes());
            bytes.extend(b);
        }
    }
    let mut msg = [0; 40];
    msg[..8].copy_from_slice(b"SSQL1RD1");
    msg[8..].copy_from_slice(&HostKeccak256.keccak256(&bytes));
    Ok(msg)
}

/// Wire: minute, roster length, signer count, public keys, whether the members vote for stake and then eight bytes of it each, and ordered (index, signature) pairs.
pub fn verify(anchor: &v::Handoff, now: u64, data: &[u8], inbox: &Records, outbox: &Records, proof: &[u8]) -> Result<Window, String> {
    verify_read(anchor, now, proof, |minute| Ok(message(anchor, minute, data, inbox, outbox)?.to_vec()))?;
    window(data)
}

/// Every read certificate uses the same roster and canonical encoding.
/// The verifier constructs a domain-specific message at the signed minute.
pub(crate) fn verify_read(anchor: &v::Handoff, now: u64, proof: &[u8],
                         statement: impl FnOnce(u64) -> Result<Vec<u8>, String>) -> Result<(), String> {
    let prefix = proof.first_chunk::<10>().ok_or("missing L1 read certificate")?;
    let minute = u64::from_le_bytes(prefix[..8].try_into().unwrap());
    if minute.abs_diff(now / 60) > 1 {
        return Err("stale L1 read certificate".into());
    }
    let (n, k) = (prefix[8] as usize, prefix[9] as usize);
    let staked = match proof.get(10 + 32 * n) {
        Some(0) => 0,
        Some(1) => n,
        _ => return Err("invalid L1 read certificate roster".into()),
    };
    if n > v::MAX_MEMBERS || k > n || proof.len() != 11 + 32 * n + 8 * staked + 65 * k {
        return Err("invalid L1 read certificate length".into());
    }
    let (keys, rest) = proof[10..].split_at(n * 32);
    let (stakes, sigs) = rest[1..].split_at(8 * staked);
    let stakes = stakes.chunks_exact(8).map(|s| u64::from_le_bytes(s.try_into().unwrap())).collect();
    let members = keys.chunks_exact(32).map(|k| k.try_into().unwrap()).collect();
    let signatures: Vec<_> = sigs.chunks_exact(65).map(|s| (u32::from(s[0]), s[1..].try_into().unwrap())).collect();
    let msg = statement(minute)?;
    if signatures.windows(2).any(|p| p[0].0 >= p[1].0) || !certified(anchor, &msg, &Certificate { members, stakes, signatures }) {
        return Err("no pinned quorum for the L1 snapshot".into());
    }
    Ok(())
}

/// The last certified legacy header fixes the consumed prefix too.
pub fn matches_header(data: &[u8], h: &v::Header) -> bool {
    data.len() == v::VAULT_SPACE && data[v::V_INBOX..v::V_INBOX_CHAIN] == h.inbox.to_le_bytes()
        && data[v::V_INBOX_CHAIN..v::V_TAKEN] == h.inbox_chain
}
