// SPDX-License-Identifier: AGPL-3.0-or-later
//! A reader with the pinned network manifest, an L1 freeze and no local batch archive.
use futures_util::{StreamExt, stream};
use std::collections::BTreeMap;
use std::time::Duration;

use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message};
use dsig_solana_wire::keccak::HostKeccak256;
use panzk_zkvm::solana_squared::{
    Account, NATIVE,
    batch::{Place, stripes::Collector},
    flow_keeper::FlowClear,
    net,
    operator::{certified, follow},
    shielded_amm::Shielded,
    step::{Ledger, Root, child::Code, claims::key_of, narrow, settle::header_of},
};
use serde_json::{Value, json};

use crate::{
    below::{Below, Kept},
    book::{DeskState, Held, PoolEnv, accounts_of, address_of, flows_of},
    config::NetworkManifest,
    l1::L1VaultSnapshot,
    note_history::{History, Told},
    wire::{BinReader, BinWriter},
};

const MAGIC: &[u8; 8] = b"SSQASIDE";
/// Of a network that published each ledger inside whole whenever it settled. Its own build reads it.
const WHOLE: &[u8; 8] = b"SSQEXIT1";
const MOST: usize = 64 << 20;

/// The step tape updates account commitments. For the accounts whose *contents*
/// are needed at freeze, publish their public changes too, of the ledgers
/// inside as well: what a batch publishes is as long as what it did, or it
/// would be too long for a peer to take once a ledger is large, and that is
/// seen only after the batch is locked. The unreferenced blocks precede the existing directory and Solana image trailers.
pub(crate) fn beside(pre: &DeskState, post: &DeskState) -> Result<Vec<Root>, String> {
    let mut w = BinWriter::new();
    let changed = post
        .notes
        .as_ref()
        .filter(|s| pre.notes.as_ref().map(|p| p.commitment()) != Some(s.commitment()) || !post.records.pool.is_empty());
    if changed.is_none() && post.below == pre.below {
        return Ok(vec![]);
    }
    w.bool(changed.is_some());
    if let Some(s) = changed {
        let told = Told::of(
            pre.seq + 1,
            s,
            &post.leaves,
            &post.spent,
            post.records.pool.iter(),
            [pre.leaves.len(), pre.spent.len(), 0],
        );
        w.bytes(&serde_json::to_vec(&told).map_err(|e| e.to_string())?);
        for x in s.reserve() {
            w.u64(x)
        }
        w.u32(s.pending().len() as u32);
        for (cm, clear) in s.pending() {
            w.fixed(cm);
            w.fixed(&clear.to_bytes());
        }
    }
    Kept::write_changes(&mut w, &post.below, &pre.below);
    let mut b = w.finish();
    let len = b.len() as u64;
    b.resize((b.len() + 16).next_multiple_of(32) - 16, 0);
    b.extend(MAGIC);
    b.extend(len.to_le_bytes());
    Ok(b.as_chunks::<32>()
        .0
        .iter()
        .map(|r| std::array::from_fn(|j| u64::from_le_bytes(r[8 * j..8 * j + 8].try_into().unwrap())))
        .collect())
}

fn extra(mut b: &[u8], images: bool) -> Option<&[u8]> {
    let end = |b: &[u8]| usize::try_from(u64::from_le_bytes(*b.last_chunk::<8>()?)).ok();
    if images {
        b = b.get(..b.len().checked_sub(end(b)?.checked_add(1)?.checked_mul(8)?)?)?;
    }
    if b.last_chunk::<16>()?[..8] == *b"ssq-dir2" {
        b = b.get(..b.len().checked_sub(end(b)?.checked_add(2)?.checked_mul(8)?)?)?;
    }
    let last = &b.last_chunk::<16>()?[..8];
    if last == WHOLE {
        return None;
    }
    if last != MAGIC {
        return Some(&[]);
    }
    let len = end(b)?;
    let padded = len.checked_add(16)?.checked_next_multiple_of(32)?;
    let start = b.len().checked_sub(padded)?;
    b.get(start..start.checked_add(len)?)
}

/// An HTTP reply begins with the handovers, header and stake certificate.
/// Reject foreign roots and stale sequences before consuming any stripes.
fn certified_rows<'a>(anchor: &Handoff, seq: u64, prev: &[u8; 50], trail: &[u8; 32], b: &'a [u8]) -> Option<(Header, &'a [u8])> {
    let mut r = BinReader::new(b);
    let walk = crate::core::unpacked_walk(r.slice(16 << 20)?)?;
    let h = Header::from_bytes(&r.fixed()?);
    if h.instance != anchor.instance || h.seq != seq || h.prev_state != *prev || h.trail != *trail {
        return None;
    }
    let cert = crate::core::unpacked(&mut r)?;
    let roster = follow(anchor, &walk)?;
    (h.epoch == roster.epoch && certified(&roster, &cert_message(&h.digest(&HostKeccak256)), &cert)).then_some((h, r.0))
}

#[derive(Default)]
pub struct Recovered {
    pub ledger: Ledger,
    pub below: Below,
    pub held: BTreeMap<[u8; 32], Held>,
    pub bridged_mints: Vec<crate::config::BridgedMint>,
    notes: Option<Told>,
    pending: BTreeMap<[u8; 32], FlowClear>,
    reserve: [u64; 2],
}

/// What batch `seq` did to the history of the private notes, by the data that it published, as an answer to somebody who has the history before it. `Some(None)`: nothing. `None`: this is no batch's data.
pub(crate) fn notes_in(seq: u64, data: &[u8]) -> Option<Option<Told>> {
    let mut one = Recovered::default();
    // What follows of the ledgers inside is said to whoever has them as they were.
    one.extend_notes(seq, &mut BinReader::new(extra(data, !accounts_of(data)?.is_empty())?))?;
    let (reserve, pending) = (one.reserve, one.pending);
    Some(one.notes.map(|t| t.with_coded_flow(reserve, &pending)))
}

impl Recovered {
    fn extend(&mut self, seq: u64, bytes: &[u8]) -> Option<()> {
        if bytes.is_empty() {
            return Some(());
        }
        let mut r = BinReader::new(bytes);
        self.extend_notes(seq, &mut r)?;
        self.below = Kept::read_changes(&mut r, &self.below)?;
        r.is_empty().then_some(())
    }

    fn extend_notes(&mut self, seq: u64, r: &mut BinReader<'_>) -> Option<()> {
        if r.is_empty() {
            return Some(());
        }
        if r.bool()? {
            let mut next: Told = serde_json::from_slice(r.slice(MOST)?).ok()?;
            if next.seq != seq + 1 {
                return None;
            }
            if let Some(mut old) = self.notes.take() {
                old.leaves.append(&mut next.leaves);
                old.spent.append(&mut next.spent);
                old.records.append(&mut next.records);
                (next.leaves, next.spent, next.records) = (old.leaves, old.spent, old.records);
            }
            self.notes = Some(next);
            self.reserve = [r.u64()?, r.u64()?];
            self.pending.clear();
            for _ in 0..r.u32()? {
                if self.pending.insert(r.fixed()?, FlowClear::from_bytes(&r.fixed()?)?).is_some() {
                    return None;
                }
            }
        }
        Some(())
    }

    pub fn shielded(&self, pool: &PoolEnv, inst: Root) -> Result<(History, Shielded), String> {
        let told = self.notes.as_ref().ok_or("no shielded history in the recovered batches")?;
        let history = History::from_coded(told, self.reserve, &self.pending)?;
        let root = self.ledger.get(&pool.notes).and_then(Account::as_vk).and_then(|v| narrow(&v.commitment))
            .ok_or("no private notes account at the frozen root")?;
        let s = history.account(pool, inst, &root)?;
        Ok((history, s))
    }

    pub fn account(&self, key: &Root) -> Result<Value, String> {
        let a = self.ledger.get(key).ok_or("no such frozen account")?;
        let held = self.held.get(&address_of(key));
        let page = hex::encode(self.ledger.escape(key, 0).ok_or("no frozen opening")?);
        let bridged = crate::core::bridged_json(&self.ledger, a, &self.bridged_mints);
        let bridge_openings = crate::core::bridge_openings_json(&self.ledger, &self.bridged_mints);
        Ok(json!({
            "lamports": net(&a.holds(), NATIVE).to_string(), "nonce": a.as_vk().map(|v| v.nonce.to_string()),
            "account_hex": hex::encode(a.to_bytes()), "owner_hex": held.map(|h| hex::encode(h.owner)),
            "data_hex": held.map(|h| hex::encode(&h.data)), "number": held.map(|h| h.mark.to_string()),
            "bridged": bridged,
            "bridge_openings": bridge_openings,
            "escape": { "self": page, "one_time": page }
        }))
    }
}

/// Optional owner-provisioned vouchers are scoped to this vault, exact
/// endpoint and sequence. Never follow redirects with payment material.
async fn response(client: &reqwest::Client, vault: &[u8; 32], seq: u64, peer: &str) -> Option<Vec<u8>> {
    let base = peer.trim_end_matches('/');
    let mut get = client.get(format!("{base}/da/zoda/{seq}/stripes"));
    if let Some(dir) = std::env::var_os("SOLANA_SQUARED_ZODA_VOUCHERS") {
        let target = blake3::hash(base.as_bytes()).to_hex();
        let file = std::path::PathBuf::from(dir)
            .join(hex::encode(vault))
            .join(target.as_str())
            .join(format!("{seq}.dtik"));
        match tokio::fs::read(file).await {
            Ok(ticks) if !ticks.is_empty() && ticks.len() <= 8192 * 108 && ticks.len() % 108 == 0 => {
                get = get.body(ticks);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            _ => return None,
        }
    }
    let mut r = get.send().await.ok()?.error_for_status().ok()?;
    if r.content_length().is_some_and(|n| n > super::MAX_REPLY as u64) {
        return None;
    }
    let mut data = Vec::new();
    while let Some(chunk) = r.chunk().await.ok()? {
        if chunk.len() > super::MAX_REPLY - data.len() {
            return None;
        }
        data.extend_from_slice(&chunk);
    }
    Some(data)
}

/// Bound concurrent reads. Dropping the stream cancels the other requests
/// as soon as k distinct openings pass, including boundary copies.
async fn fetch(
    client: &reqwest::Client,
    peers: &[String],
    anchor: &Handoff,
    epoch: u64,
    seq: u64,
    prev: &[u8; 50],
    trail: &[u8; 32],
) -> Result<(Header, Vec<u8>), String> {
    let mut replies = stream::iter(peers.iter().map(|url| response(client, &anchor.instance, seq, url))).buffer_unordered(8);
    let mut found = None;
    while let Some(reply) = replies.next().await {
        let Some(b) = reply else { continue };
        let Some((h, packet)) = certified_rows(anchor, seq, prev, trail, &b) else {
            continue;
        };
        if h.epoch != epoch {
            continue;
        }
        let (header, rows) = found.get_or_insert_with(|| (h, Collector::new(&h.zoda)));
        if h == *header && rows.take(packet) {
            break;
        }
    }
    let (h, rows) = found.ok_or_else(|| format!("batch {seq}: no stake-certified header"))?;
    Ok((h, rows.finish().map_err(|e| format!("batch {seq}: {e:?}"))?))
}

/// L1 counts settlements from one. Headers count from zero. No post-freeze
/// certificate can advance this loop, even if all peers offer one.
pub fn reconstruct_escape_from_zoda_stripes(m: &NetworkManifest, vault: &L1VaultSnapshot, peers: &[String]) -> Result<Recovered, String> {
    if !vault.frozen {
        return Err("the vault has not frozen".into());
    }
    let anchor = m.handoff()?;
    if anchor.instance != m.vault_address()? {
        return Err("the roster names a different vault".into());
    }
    let mut state = Recovered {
        ledger: m.genesis_ledger()?,
        bridged_mints: m.bridged_mints.clone(),
        ..Default::default()
    };
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| e.to_string())?;
    let client = reqwest::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(20))
        .build()
        .map_err(|e| e.to_string())?;
    let (mut trail, mut inbox_chain) = ([0; 32], [0; 32]);
    for seq in 0..vault.seq {
        let (h, data) = runtime.block_on(fetch(
            &client,
            peers,
            &anchor,
            m.shares().epoch_of(seq),
            seq,
            &state.ledger.commitment(),
            &trail,
        ))?;
        let (deposits, exits) = flows_of(&data).ok_or("invalid recovered crossings")?;
        let images = accounts_of(&data).ok_or("invalid recovered account images")?;
        let at = Place {
            instance: h.instance,
            epoch: h.epoch,
            seq,
            inbox_chain,
            tip: h.tip,
            trail,
        };
        if header_of(&at, state.ledger.inbox, &h.prev_state, &h.post_state, &deposits, &exits, h.zoda).ok() != Some(h) {
            return Err(format!("batch {seq} has different crossings"));
        }
        state.ledger.replay(&data).map_err(|e| format!("batch {seq} replay: {e:?}"))?;
        if h.post_state != state.ledger.commitment() {
            return Err(format!("batch {seq} state mismatch"));
        }
        extra(&data, !images.is_empty())
            .and_then(|b| state.extend(seq, b))
            .ok_or("invalid escape data")?;
        state.held.extend(images);
        state.held.retain(|k, h| state.ledger.data_of(&key_of(k)) == Some(h.digest()));
        (trail, inbox_chain) = (h.leaves(&HostKeccak256), h.inbox_chain);
    }
    if state.ledger.commitment().as_slice() != vault.state || state.ledger.inbox != vault.inbox {
        return Err("recovered ledger differs from the frozen vault".into());
    }
    if let Some(tree) = m.execution.tree()? {
        Kept::hold(&state.below, &state.ledger, &Code { tree })?;
    }
    Ok(state)
}

#[cfg(all(test, feature = "litesvm-backend"))]
impl Recovered {
    /// What [`reconstruct_escape_from_zoda_stripes`] does with the data of batch `seq`, once it has it.
    pub(crate) fn take(&mut self, seq: u64, data: &[u8]) -> Result<(), String> {
        let images = accounts_of(data).ok_or("invalid recovered account images")?;
        self.ledger.replay(data).map_err(|e| format!("batch {seq} replay: {e:?}"))?;
        extra(data, !images.is_empty()).and_then(|b| self.extend(seq, b)).ok_or("invalid escape data")?;
        self.held.extend(images);
        self.held.retain(|k, h| self.ledger.data_of(&key_of(k)) == Some(h.digest()));
        Ok(())
    }

    /// What it asks at the end.
    pub(crate) fn whole(&self, code: Option<&Code>) -> Result<(), String> {
        code.map_or(Ok(()), |c| Kept::hold(&self.below, &self.ledger, c))
    }
}
