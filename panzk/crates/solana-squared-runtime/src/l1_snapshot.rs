// SPDX-License-Identifier: AGPL-3.0-or-later
//! A fixed read for all wallets. Each witness independently reads the finalized
//! vault and the same accounts in one bank. It never signs caller-supplied data.
//! The pinned read quorum vouches for these account bytes, including the holes.
//! Its trust includes the members' L1 providers. This is separate from the
//! certificate on the last legacy batch and its data availability sample.

use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use ed25519_dalek::{Signer as _, SigningKey};
use futures_util::{stream::FuturesUnordered, StreamExt as _};
use panzk_zkvm::solana_squared::operator::{Certificate, certified, signed_by};
use serde::Serialize;
use serde_json::Value;

use crate::config::NetworkManifest;
use crate::faucet::Calls;
use crate::l1::SolanaRpcL1Client;

#[path = "l1_snapshot_proof.rs"]
pub(crate) mod proof;
pub(crate) const WITNESS: &str = "/v1/oblivious/l1-witness";
const FRESH: Duration = Duration::from_secs(2);

pub(crate) fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_secs()
}

#[derive(Serialize)]
struct Record {
    data_hex: String,
    seq: String,
}

pub(crate) struct Snapshot {
    pub(crate) head: proof::Window,
    vault_hex: String,
    records: Vec<Record>,
    inbox: Vec<Record>,
    minute: u64,
    message: [u8; 40],
    witnesses: tokio::sync::OnceCell<Result<String, String>>,
}

impl Snapshot {
    #[cfg(test)]
    pub(crate) fn fixture() -> Self {
        Self {
            head: proof::Window { clean: false, settled: 100, deposits: 0, first: 1, inbox_from: 0 },
            vault_hex: "ab".into(), records: vec![Record { seq: "99".into(), data_hex: "cd".into() }],
            inbox: vec![], minute: 0, message: [0; 40], witnesses: Default::default(),
        }
    }

    fn new(m: &NetworkManifest, vault: Vec<u8>, inbox: proof::Records, records: proof::Records) -> Result<Self, String> {
        let anchor = m.handoff()?;
        if anchor.instance != m.vault_address()? {
            return Err("read committee is pinned to another vault".into());
        }
        let head = proof::window(&vault)?;
        let minute = now() / 60;
        let message = proof::message(&anchor, minute, &vault, &inbox, &records)?;
        let rows = |rs: proof::Records| rs.into_iter().map(|(n, b)| Record { seq: n.to_string(), data_hex: hex::encode(b) }).collect();
        Ok(Self { head, vault_hex: hex::encode(vault), records: rows(records), inbox: rows(inbox), minute, message, witnesses: Default::default() })
    }

    pub(crate) fn with_header<'a>(&'a self, light_hex: &'a str, witness_hex: &'a str) -> impl Serialize + 'a {
        #[derive(Serialize)]
        struct Answer<'a> {
            from: String,
            light_hex: &'a str,
            witness_hex: &'a str,
            records: &'a [Record],
            inbox: &'a [Record],
            settled: String,
            vault_hex: &'a str,
        }
        Answer {
            from: self.head.first.to_string(),
            light_hex,
            witness_hex,
            records: &self.records,
            inbox: &self.inbox,
            settled: self.head.settled.to_string(),
            vault_hex: &self.vault_hex,
        }
    }

    /// One fan-out per cached window, including on failure. A member returns
    /// exactly one signature. Its address, key and index come from the manifest.
    async fn collect(&self, m: &NetworkManifest) -> Result<String, String> {
        collect_read(m, WITNESS, self.minute, &self.message).await
    }
}

async fn collect_read(m: &NetworkManifest, path: &str, minute: u64, message: &[u8]) -> Result<String, String> {
    let anchor = m.handoff()?;
    let members = m.member_pubkeys()?;
    if members.len() != anchor.committee_size as usize || members.len() > dsig_solana_wire::bridge_vault::MAX_MEMBERS {
        return Err("wrong size of the read committee".into());
    }
    let client = reqwest::Client::builder().timeout(Duration::from_secs(8)).redirect(reqwest::redirect::Policy::none()).build().map_err(|e| e.to_string())?;
    let mut pending = FuturesUnordered::new();
    for (i, member) in m.members.iter().enumerate() {
        let url = format!("{}{path}", crate::net::base_url(&member.endpoint));
        let request = client.get(url);
        pending.push(async move {
            let r = request.send().await.ok()?.error_for_status().ok()?;
            if r.content_length() != Some(64) { return None }
            let sig: [u8; 64] = r.bytes().await.ok()?.as_ref().try_into().ok()?;
            Some((i, sig))
        });
    }
    let mut cert = Certificate { members, stakes: m.stakes(), signatures: vec![] };
    while let Some(answer) = pending.next().await {
        let Some((i, sig)) = answer else { continue };
        let key = cert.members[i];
        if signed_by(&key, message, &sig) {
            cert.signatures.push((i as u32, sig));
            if certified(&anchor, message, &cert) { break }
        }
    }
    cert.signatures.sort_by_key(|s| s.0);
    if !certified(&anchor, message, &cert) {
        return Err("no quorum observed this snapshot yet".into());
    }
    let mut bytes = minute.to_le_bytes().to_vec();
    bytes.extend([cert.members.len() as u8, cert.signatures.len() as u8]);
    bytes.extend(cert.members.as_flattened());
    bytes.push(!cert.stakes.is_empty() as u8);
    cert.stakes.iter().for_each(|s| bytes.extend(s.to_le_bytes()));
    for (i, sig) in cert.signatures {
        bytes.push(i as u8);
        bytes.extend(sig);
    }
    Ok(hex::encode(bytes))
}

/// The local read is shared between all callers, whether signing or gathering.
pub(crate) struct L1Desk {
    manifest: NetworkManifest,
    signer: Option<Arc<SigningKey>>,
    l1: OnceLock<SolanaRpcL1Client>,
    calls: Calls,
    kept: Mutex<Option<(Instant, Result<Arc<Snapshot>, String>)>>,
    /// Consolidation widths permanently kept on L1 (`OP_KEEP_VK`, immutable forever): `[Two, Four, Eight]`.
    /// Closeable keys are always checked live so `OP_CLOSE_VK` takes effect immediately with zero stale window.
    kept_consolidations: Mutex<[bool; 3]>,
}

impl L1Desk {
    pub(crate) fn new(manifest: NetworkManifest, signer: Option<Arc<SigningKey>>) -> Self {
        Self { manifest, signer, l1: OnceLock::new(), calls: Calls::default(), kept: Mutex::default(), kept_consolidations: Mutex::default() }
    }

    fn l1(&self) -> Result<&SolanaRpcL1Client, String> {
        if self.l1.get().is_none() {
            let _ = self.l1.set(SolanaRpcL1Client::from_manifest(&self.manifest, None, None)?);
        }
        Ok(self.l1.get().expect("set above"))
    }

    pub(crate) fn look(&self) -> Result<Arc<Snapshot>, String> {
        let mut kept = self.kept.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((at, v)) = kept.as_ref() && at.elapsed() < FRESH {
            return v.clone();
        }
        let v = self.l1().and_then(|l| l.settled_whole()).and_then(|(data, inbox, records)| Snapshot::new(&self.manifest, data, inbox, records)).map(Arc::new);
        *kept = Some((Instant::now(), v.clone()));
        v
    }

    pub(crate) fn sign_notes(&self, root: &[u8; 32]) -> Result<Vec<u8>, String> {
        let key = self.signer.as_ref().ok_or("not a member")?;
        let msg = panzk_zkvm::solana_squared::shielded_note::sync::witness(root, now() / 60);
        Ok(key.sign(&msg).to_bytes().to_vec())
    }

    pub(crate) async fn note_witnesses(&self, root: &[u8; 32]) -> Result<String, String> {
        let minute = now() / 60;
        let msg = panzk_zkvm::solana_squared::shielded_note::sync::witness(root, minute);
        collect_read(&self.manifest, crate::net::note_sync::WITNESS, minute, &msg).await
    }

    pub(crate) fn sign(&self) -> Result<Vec<u8>, String> {
        let key = self.signer.as_ref().ok_or("not a member")?;
        Ok(key.sign(&self.look()?.message).to_bytes().to_vec())
    }

    pub(crate) async fn witnesses<'a>(&self, s: &'a Snapshot) -> Result<&'a str, &'a str> {
        s.witnesses.get_or_init(|| s.collect(&self.manifest)).await.as_deref().map_err(String::as_str)
    }

    pub(crate) fn call(&self, body: &[u8]) -> Result<Value, String> {
        Ok(self.calls.make(&self.l1()?.rpc, body)?)
    }

    /// Check that the consolidation key of `width` is enabled and sealed on L1 before a sequencer admits it.
    /// Only permanently kept (`OP_KEEP_VK`) keys are cached; closeable keys are always queried live so closing
    /// a key cannot leave a stale admission window.
    pub(crate) fn consolidation_sealed(&self, width: dreggference_wire::pool5::ConsolidateWidth) -> Result<(), String> {
        if self.manifest.custody.is_some() || self.manifest.genesis_pool.as_ref().is_none_or(|p| !p.shown_to_l1) {
            return Ok(());
        }
        let idx = match width {
            dreggference_wire::pool5::ConsolidateWidth::Two => 0,
            dreggference_wire::pool5::ConsolidateWidth::Four => 1,
            dreggference_wire::pool5::ConsolidateWidth::Eight => 2,
        };
        if self.kept_consolidations.lock().unwrap_or_else(|e| e.into_inner())[idx] {
            return Ok(());
        }
        let kept = self.l1()?.consolidation_key_sealed(&self.manifest, width)?;
        if kept {
            self.kept_consolidations.lock().unwrap_or_else(|e| e.into_inner())[idx] = true;
        }
        Ok(())
    }
}
