// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a wallet needs of Solana, asked of a node of the network and not of Solana's RPC, whose operator would see the wallet's address on the network beside its
//! address on Solana.
//!
//! * **`GET /v1/oblivious/l1-snapshot`** is the same for everybody, and takes no question: the vault's account, whole, and the records of what its last [`RECORDS`] batches pay.
//!   A wallet looks in it for itself, so neither its address nor the batch that pays it is named. The node is not believed: the vault says which state it settled last and the
//!   trail of all batches up to there, and with it comes the header of that batch, which a quorum of the committee signed and which has both (`light::settled` in the wallet's module). So a node
//!   cannot show a settlement of anything that the committee did not certify. It can show an old one, or show a certified batch as settled before it is: then Solana refuses the
//!   transaction that the wallet makes by it, and nothing is lost.
//! * **`POST /solana`**, for requests that came through the relays ([`crate::onion`]), makes one of the calls of Solana's RPC that wallets have ([`crate::faucet`]): the lamports at the wallet's own address, a
//!   blockhash, a transaction to send. These do name an address, and the node and the RPC see it. What they do not see is whose it is on the network.
//!
//! The nullifiers of private notes have such an answer already, `GET /pool/buckets`, which the certified state of the shielded account checks
//! ([`panzk_zkvm::solana_squared::routed_nullifiers::ObliviousSync`]).

use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

use serde::Serialize;
use serde_json::Value;

use crate::config::NetworkManifest;
use crate::faucet::Calls;
use crate::l1::SolanaRpcL1Client;

/// Batches whose records are shown, with the vault as many accounts as one call of Solana's RPC names.
pub const RECORDS: u64 = 99;
/// How long an answer is good for everybody.
const FRESH: Duration = Duration::from_secs(2);

#[derive(Serialize)]
struct Record {
    data_hex: String,
    seq: String,
}

/// The cached part of a snapshot. Only the last header is fetched per request.
pub(crate) struct Snapshot {
    pub(crate) settled: u64,
    vault_hex: String,
    records: Vec<Record>,
}

impl Snapshot {
    pub(crate) fn new(settled: u64, vault: Vec<u8>, records: Vec<(u64, Vec<u8>)>) -> Self {
        let records = records.into_iter().map(|(n, b)| Record { seq: n.to_string(), data_hex: hex::encode(b) }).collect();
        Self { settled, vault_hex: hex::encode(vault), records }
    }

    pub(crate) fn with_header<'a>(&'a self, light_hex: &'a str) -> impl Serialize + 'a {
        #[derive(Serialize)]
        struct Answer<'a> {
            from: String,
            light_hex: &'a str,
            records: &'a [Record],
            settled: String,
            vault_hex: &'a str,
        }
        Answer {
            from: self.settled.saturating_sub(RECORDS).to_string(),
            light_hex,
            records: &self.records,
            settled: self.settled.to_string(),
            vault_hex: &self.vault_hex,
        }
    }
}

/// Solana as this node shows it to wallets.
pub(crate) struct L1Desk {
    manifest: NetworkManifest,
    l1: OnceLock<SolanaRpcL1Client>,
    calls: Calls,
    kept: Mutex<Option<(Instant, Arc<Snapshot>)>>,
}

impl L1Desk {
    pub(crate) fn new(manifest: NetworkManifest) -> Self {
        L1Desk { manifest, l1: OnceLock::new(), calls: Calls::default(), kept: Mutex::default() }
    }

    fn l1(&self) -> Result<&SolanaRpcL1Client, String> {
        if self.l1.get().is_none() {
            let _ = self.l1.set(SolanaRpcL1Client::from_manifest(&self.manifest, None, None)?);
        }
        Ok(self.l1.get().expect("set above"))
    }

    /// How many batches Solana has settled, and the answer but for the header of the last. Blocks; whoever comes meanwhile waits for the same look.
    pub(crate) fn look(&self) -> Result<Arc<Snapshot>, String> {
        let mut kept = self.kept.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((at, v)) = kept.as_ref()
            && at.elapsed() < FRESH
        {
            return Ok(v.clone());
        }
        let (settled, vault, records) = self.l1()?.settled_whole(RECORDS)?;
        let v = Arc::new(Snapshot::new(settled, vault, records));
        *kept = Some((Instant::now(), v.clone()));
        Ok(v)
    }

    /// Make a wallet's call. Blocks.
    pub(crate) fn call(&self, body: &[u8]) -> Result<Value, String> {
        Ok(self.calls.make(&self.l1()?.rpc, body)?)
    }
}
