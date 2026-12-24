// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared setup for the node's integration tests: a `DRGTAB01` escrow as `OPEN_PQ_TAB` leaves it
//! on chain, registered on a running worker, with the payer session that funds it.

pub mod query_key;

use dreggference_node::binwire::SessionSigner;
use dreggference_node::channel::{PqTabPayer, PqTabTerms};
use dreggference_node::http_node::{HttpWorkerClient, WorkerHttpServer};
use dreggference_sdk::pq_tab::pq_tab_pda;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{TabEscrow, MIN_CLAIM_GRACE_SLOTS};
use ed25519_dalek::SigningKey;
use query_key::QueryKey;
use solana_address::Address;

/// Open a lamport escrow of `max_ticks * unit_price` from a fresh payer to `worker` for
/// `model_id` and have `srv` verify its ticks. `salt` separates escrows of one test. Returns the
/// payer session, the signer of the escrow's session binds and the query key its payer bound.
pub fn open_sol_tab(
    srv: &WorkerHttpServer,
    program: Address,
    worker: Address,
    model_id: u64,
    max_ticks: u32,
    unit_price: u64,
    salt: u8,
) -> (PqTabPayer, SessionSigner, QueryKey) {
    let payer_key = SigningKey::from_bytes(&[salt.wrapping_add(2); 32]);
    let payer = Address::new_from_array(payer_key.verifying_key().to_bytes());
    let terms = PqTabTerms {
        nonce: [salt; 32],
        allowance_id: [0x5A; 32],
        max_ticks,
        unit_price,
        expiry_slot: 1_000_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: [0x71; 32],
        worker_ed448_id: [0x72; 32],
        model_id,
        payment_decimals: 9,
    };
    let session = PqTabPayer::new(program, &payer, worker, terms, None, [salt.wrapping_add(1); 32])
        .expect("valid terms");
    let (tab, bump) = pq_tab_pda(&program, &payer, &terms.nonce);
    let escrow = TabEscrow::opened(
        sha256,
        tab.as_array(),
        *payer.as_array(),
        *worker.as_array(),
        session.open_args(),
        NATIVE_SOL_MINT,
        bump,
        0,
    );
    let mut data = vec![0u8; TabEscrow::LEN];
    escrow.pack(&mut data).expect("416 B");
    srv.register_tab_escrow(tab, &data).expect("worker accepts its own escrow");
    let query_key = QueryKey::new(&payer_key, tab.to_bytes());
    query_key.register(&HttpWorkerClient::new(srv.base_url())).expect("the payer binds its query key");
    (session, SessionSigner::new(tab.to_bytes(), payer_key), query_key)
}
