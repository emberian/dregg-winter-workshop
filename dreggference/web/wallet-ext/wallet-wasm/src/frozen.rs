// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pin the L1 freeze and authenticate replies before the local prover receives a public replay job.
#[cfg(not(target_arch = "wasm32"))]
pub use crate::frozen_reader::{Ledger, stripes};
#[cfg(not(target_arch = "wasm32"))]
use crate::json::Hex;
use crate::light::{Reader, certified_stripes, entry};
#[cfg(not(target_arch = "wasm32"))]
use crate::{
    json::{Bytes, Num},
    light::Row,
};
use dsig_solana_wire::keccak::HostKeccak256;

#[cfg(not(target_arch = "wasm32"))]
record! {
    /// The opening is in the same format as VerifyAccount. The tapes include
    /// encrypted note records and public history for the local note prover.
    pub struct FrozenPage {
        pub state_root: Hex<32>,
        pub opening: Bytes,
        pub tapes: Vec<Row>,
    }
}

/// The blob holds the L1 vault bytes, genesis snapshot and one group per
/// certified header. Strings of bytes are prefixed by a LE32 size. A group
/// starts with a LE32 count, followed by that many framed HTTP replies.
pub fn prepare(pins: &crate::intent::Pins, account: &[u8; 32], blob: &[u8]) -> Result<Vec<u8>, String> {
    let mut input = Reader(blob);
    let raw = input.frame().ok_or("missing vault")?;
    crate::custody::head(pins, raw, None)?;
    let v = dsig_solana_wire::bridge_vault::VaultV3::from_bytes(raw).ok_or("invalid vault")?;
    let anchor = entry(&pins.anchor.as_ref().ok_or("missing committee anchor")?.0)?;
    if !v.frozen || Some(anchor.instance) != pins.vault.as_ref().map(|p| p.0) {
        return Err("expected a frozen vault of the pinned committee".into());
    }
    let genesis = input.frame().ok_or("missing genesis")?;
    let mut prev = [0; 50];
    prev[..32].copy_from_slice(genesis.get(8..40).ok_or("truncated genesis")?);
    let mut job = b"SSQZODA1".to_vec();
    job.extend(v.state_root);
    job.extend(v.consumed_seq.to_le_bytes());
    job.extend(account);
    job.extend((genesis.len() as u32).to_le_bytes());
    job.extend(genesis);
    let mut trail = [0; 32];
    // V3 counts settlement proofs. Each covers at least one header. Only
    // the state and consumed inbox are pinned, never a unique history.
    // SSQLED02 places the inbox after the root, vault balance and fees.
    let mut inbox = u64::from_le_bytes(*genesis.get(56..).and_then(|b| b.first_chunk()).ok_or("truncated genesis")?);
    let mut seq = 0u64;
    let frozen = dsig_solana_wire::ledger_run::wide(&dsig_solana_wire::claim_run::dg(&v.state_root));
    let reached = |next, state, consumed| next >= v.batch_seq && state == frozen && consumed == v.consumed_seq;
    // Each iteration consumes a framed group already in the blob. No
    // untrusted count determines how many groups to fetch or allocate.
    while !input.0.is_empty() {
        if v.batch_seq == 0 || reached(seq, prev, inbox) {
            return Err("extra headers after the frozen state".into());
        }
        let mut header = None;
        let mut count = 0u32;
        let mut at = 0;
        for _ in 0..input.length().ok_or("missing seat count")? {
            let b = input.frame().ok_or("truncated seat response")?;
            let Some((h, packet)) = certified_stripes(&anchor, seq, &prev, &trail, b) else {
                continue;
            };
            if header.is_none() {
                job.extend(h.to_bytes());
                at = job.len();
                job.extend([0; 4]);
                header = Some(h);
            }
            if Some(h) != header {
                return Err("conflicting certified headers".into());
            }
            count += 1;
            job.extend((packet.len() as u32).to_le_bytes());
            job.extend(packet);
        }
        let h = header.ok_or("no certified header")?;
        job[at..at + 4].copy_from_slice(&count.to_le_bytes());
        if h.inbox < inbox || h.inbox > v.consumed_seq {
            return Err("header outside the frozen inbox".into());
        }
        inbox = h.inbox;
        prev = h.post_state;
        trail = h.leaves(&HostKeccak256);
        seq += 1;
    }
    if !reached(seq, prev, inbox) {
        return Err("headers do not end at the frozen vault".into());
    }
    Ok(job)
}

#[cfg(not(target_arch = "wasm32"))]
pub fn reconstruct_escape_from_zoda_stripes(pins: &crate::intent::Pins, account: &[u8; 32], blob: &[u8]) -> Result<FrozenPage, String> {
    let job = prepare(pins, account, blob)?;
    let frames = crate::frozen_reader::replay_job(&job)?;
    let mut r = Reader(&frames);
    let opening = Bytes(r.frame().ok_or("missing opening")?.to_vec());
    let mut tapes = Vec::new();
    while !r.0.is_empty() {
        tapes.push(Row {
            seq: Num(tapes.len() as u64),
            data_hex: Bytes(r.frame().ok_or("truncated tape")?.to_vec()),
        });
    }
    Ok(FrozenPage {
        state_root: Hex(job[8..40].try_into().unwrap()),
        opening,
        tapes,
    })
}
