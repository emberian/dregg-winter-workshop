// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Ed448 query key of a paid escrow, as `dreggference-node query` holds it: bound by the
//! escrow's payer when the escrow is registered, then signing every query billed to the escrow.

use dark_pouw::stream_reinspire::{ksk_upload_dispute58_root, KskUpload, StreamQuery};
use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::http_node::{qauth_key_bind_message, HttpWorkerClient};
use dreggference_node::worker_ed448::WorkerQueryAuth;
use dreggference_node::NodeError;
use ed25519_dalek::{Signer as _, SigningKey};

pub struct QueryKey {
    tab: [u8; 32],
    key: Ed448SigningKey,
    payer_sig: [u8; 64],
}

impl QueryKey {
    /// A query key for the escrow at `tab`, bound by `payer`, the escrow's Ed25519 payer key.
    pub fn new(payer: &SigningKey, tab: [u8; 32]) -> Self {
        let key = Ed448SigningKey::from_seed([0x51; 57]);
        let payer_sig = payer.sign(&qauth_key_bind_message(&tab, &key.verifying_key().0)).to_bytes();
        Self { tab, key, payer_sig }
    }

    /// Register the escrow with this key on the worker (`POST /v1/tab/register`).
    pub fn register(&self, worker: &HttpWorkerClient) -> Result<(), NodeError> {
        worker
            .register_tab_with_qauth(&self.tab, &self.key.verifying_key().0, &self.payer_sig)
            .map(|_| ())
    }

    /// The authorization of query `seq` for `fee` over exactly this query and staged upload.
    pub fn authorize(
        &self,
        seq: u64,
        query: &StreamQuery,
        ksk: &[KskUpload],
        min_slot: u64,
        fee: u64,
    ) -> WorkerQueryAuth {
        WorkerQueryAuth::sign(
            self.tab,
            seq,
            query.dispute58_query_root().expect("canonical query"),
            ksk_upload_dispute58_root(ksk).expect("canonical upload"),
            min_slot,
            fee,
            &self.key,
        )
    }
}
