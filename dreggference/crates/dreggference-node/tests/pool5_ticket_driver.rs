// SPDX-License-Identifier: AGPL-3.0-or-later
//! The node's journaled Pool5 driver (`chain::payword`) runs the two `DRGPOOL5` ledger arms
//! against the compiled program (`DREGG_PROGRAM_SO`) and verifier (`DSIG_SOLANA_SBF_SO`) in an
//! in-process VM, reached only through the JSON-RPC bridge, at the production depth 12:
//!
//! 1. A worker's PayWord collection is kept with a retained exit ticket (`118`). The operator's
//!    approval is signed by the `ML-DSA-44` key its registered `OperatorNodeIdentity` pins; the
//!    driver opens it as a `Ledger` job (`117`) in its own journaled packet and the arm consumes
//!    it. A job without the approval sends nothing.
//! 2. The retained proceeds buy onward through the spend that releases the ticket (`119`). The
//!    operator admits the purchase under the buyer's spending grant (`PurchaseBook::admit`)
//!    before it signs; a purchase past the grant's cap is refused and nothing is signed.

#[path = "full_system/pool5_deployment.rs"]
mod pool5_deployment;
#[path = "full_system/rpc_bridge.rs"]
mod rpc_bridge;

use std::num::NonZeroUsize;

use dreggference_node::chain::payword::{Action, Job, Ledger, Onward, Progress, Route, SponsorBook};
use dreggference_node::chain::{ChainClient, RpcChainClient};
use dreggference_node::market_authority::{pin, present, spend_grant, Purchase, PurchaseBook};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::coreceipt_flash::{ix_deposit_pool5_note, pool5_nullifier_pda};
use dreggference_sdk::pool5_ledger::{outstanding_tickets, pool5_ledger_pda, pool5_ticket_pda, read_ticket};
use dreggference_sdk::pq_receipt::mldsa_job_pda;
use dreggference_sdk::token_2022_program_address;
use dreggference_wire::coreceipt_flash::DepositPool5NoteArgs;
use dreggference_wire::pool5::{
    pool5_owner_root, pool5_pk_prf, DrgPool5Note, Pool5InputWitness, Pool5SpendWitness, SparsePool5Tree,
    POOL5_QUAD_DEPTH,
};
use dreggference_wire::pool5_payword::{
    Pool5PayWordSettleWitness, ShieldedPayWordPayer, ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use dreggference_wire::service_offer::authority::host_id;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use pool5_deployment::{deploy, send_v1, SOL};
use rpc_bridge::{LiteSvmRpc, GENESIS};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const PAYER: u8 = 21;
const PAYEE: u8 = 20;
const SELLER: u8 = 23;
const GUARD: [u8; 32] = [22; 32];
const UNIT: u64 = 1_000;
const EXPIRY: u64 = 500;
const NOW_UNIX_S: u64 = 1_800_000_000;

fn owner(sk: u8) -> [u8; 32] {
    pool5_owner_root(&pool5_pk_prf(&[sk; 32]), &GUARD)
}

/// Drive `job` to its confirmed arm.
fn settle(rpc: &LiteSvmRpc, job: &Job, sponsor: &Keypair, book: &std::path::Path) {
    let mut client = RpcChainClient::new(rpc.url()).unwrap();
    let last = job
        .run(&mut client, sponsor, book, Action::Settle, NonZeroUsize::new(5_000).unwrap(), |_| {})
        .unwrap();
    assert!(matches!(last, Progress::Confirmed { .. }), "driver stopped at {last:?}");
    // A restarted controller finds the same confirmation and sends nothing.
    assert_eq!(job.step(&mut client, sponsor, book).unwrap(), last);
}

#[test]
#[ignore = "two depth-12 proofs and both depth-12 keys"]
fn retained_ticket_through_118_and_onward_release_through_119_by_the_node_driver() {
    // The deployment: config, one bonded operator whose identity pins its ML-DSA-44 key, a
    // depth-12 pool pinned to the Solana digests of both depth-12 keys. A quote-asset mint and a
    // depositor holding it.
    let sponsor = Keypair::new();
    let depositor = Keypair::new();
    let mint = Address::new_unique();
    let tok22 = token_2022_program_address();
    let mut depositor_tok = None;
    let pool_id = [0x61; 32];
    let d = deploy([0x61; 57], pool_id, |chain, authority| {
        for kp in [&sponsor, &depositor] {
            chain.request_airdrop(&kp.pubkey(), 500 * SOL).unwrap();
        }
        chain.create_mint(mint, tok22, authority.pubkey(), 6).unwrap();
        depositor_tok = Some(chain.create_token_account(tok22, mint, depositor.pubkey(), 1_000_000).unwrap());
    });
    let depositor_tok = depositor_tok.unwrap();
    let (rpc, program, verifier, operator, operator_key) = (&d.rpc, d.program, d.verifier, &d.operator, &d.operator_key);
    let (payword_vk, spend_vk, scope) = (d.payword_vk, d.spend_vk, d.scope);
    let asset = mint.to_bytes();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();

    // A funded channel of 12 ticks at UNIT, five of them paid to the worker.
    let mut payer = ShieldedPayWordPayer::new([11; 32], scope, 12, UNIT, EXPIRY, owner(PAYEE), owner(PAYER)).unwrap();
    let terms = *payer.terms();
    let mut seen = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
    for t in 1..=5 {
        seen.verify_wire_tick(&payer.issue_tick(t).unwrap().to_wire_bytes()).unwrap();
    }
    let (secret, salt) = ([19; 32], [31; 24]);
    let channel_note = terms.channel_note(asset, 12 * UNIT, &secret, salt);
    send_v1(
        rpc,
        &depositor,
        &[ix_deposit_pool5_note(
            &program,
            &depositor.pubkey(),
            &pool_id,
            &DepositPool5NoteArgs { note: channel_note, decimals: 6 },
            Some((&depositor_tok, &tok22)),
        )],
    );
    let (index, root) = tree.insert(channel_note.commitment()).unwrap();

    let dir = tempfile::tempdir().unwrap();
    let book = dir.path().join("sponsor-book");
    SponsorBook::create(&book, sponsor.pubkey(), 50 * SOL).unwrap();
    let route = |vk: Address, recipient: [u8; 32], memo: u8| Route {
        program: program.to_bytes(),
        pool_id,
        verifier: verifier.to_bytes(),
        vk: vk.to_bytes(),
        recipient,
        recipient_token: None,
        memo_hash: [memo; 32],
    };
    let tickets = || {
        outstanding_tickets(rpc.lock().chain.svm.get_account(&pool5_ledger_pda(&program, &pool_id)).as_ref().map(|a| a.data.as_slice()))
            .unwrap()
    };

    // 1. Retain the five ticks. The worker proves the collection into the ticket account.
    let effect = [0xEF; 32];
    let payee_salt = [0xC1; 24];
    let witness = Pool5PayWordSettleWitness {
        depth: POOL5_QUAD_DEPTH,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: root,
        pool_scope: scope,
        asset_id: asset,
        deposit_amt: 12 * UNIT,
        salt_in: salt,
        leaf_idx: index.into(),
        chan_secret: secret,
        terms,
        path: tree.opening(index).unwrap().0,
        k: 5,
        tick_preimage: seen.current_voucher().preimage,
        payee_salt,
        auth_sk: [PAYEE; 32],
        auth_guardian_policy_root: GUARD,
        binding: [0; 32],
    };
    let ledger = Ledger::retain(operator.pubkey().to_bytes(), effect, GENESIS);
    let mut retain = Job::prove_retain(route(payword_vk, [0; 32], 0x51), &witness, SolanaSecurityTier::Everyday80, ledger)
        .unwrap();
    let channel = retain.ledger().unwrap().channel;
    let ticket = pool5_ticket_pda(&program, &pool_id, &channel);
    assert_eq!(retain.route().recipient, ticket.to_bytes(), "the proof binds the ticket as recipient");

    // Unapproved, the driver signs nothing.
    let mut client = RpcChainClient::new(rpc.url()).unwrap();
    let refused = retain
        .run(&mut client, &sponsor, &book, Action::Settle, NonZeroUsize::new(4).unwrap(), |_| {})
        .unwrap_err();
    assert!(refused.to_string().contains("missing operator approval"), "{refused}");
    assert_eq!(SponsorBook::read(&book).unwrap().committed(), 0);

    retain.approve_retain(operator_key).unwrap();
    settle(rpc, &retain, &sponsor, &book);
    let held = read_ticket(&rpc.lock().chain.svm.get_account(&ticket).expect("ticket created").data).unwrap();
    let collected = retain.verified_statement().unwrap();
    let (proceeds_index, _) = tree.insert(collected.payee_proceeds_cm).unwrap();
    tree.insert(collected.payer_refund_cm).unwrap();
    assert_eq!(
        (held.channel, held.operator, held.effect, held.first_output),
        (channel, operator.pubkey().to_bytes(), effect, proceeds_index)
    );
    assert_eq!(tickets(), 1);
    let approval = mldsa_job_pda(&program, &retain.approval_digest().unwrap(), &sponsor.pubkey());
    assert!(rpc.lock().chain.svm.get_account(&approval).is_none(), "the arm consumed the approval job");
    assert_eq!(SponsorBook::read(&book).unwrap().approvals(), 1, "the approval packet is journaled");

    // 2. Release the ticket with an onward purchase of 3,000 under a buyer's grant capped at
    // 4,000: the worker pays the seller and keeps 2,000 as change.
    let proceeds = terms.payee_proceeds_note(asset, 5 * UNIT, payee_salt);
    let (proceeds_path, root) = tree.opening(proceeds_index).unwrap();
    let spend = Pool5SpendWitness {
        depth: POOL5_QUAD_DEPTH,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        in_notes: [
            Pool5InputWitness {
                note: proceeds,
                is_dummy: false,
                leaf_idx: proceeds_index.into(),
                sk_spend: [PAYEE; 32],
                guardian_policy_root: GUARD,
                path: proceeds_path,
            },
            Pool5InputWitness {
                note: DrgPool5Note::standard(asset, 0, owner(PAYEE), [0x5A; 24]),
                is_dummy: true,
                leaf_idx: 0,
                sk_spend: [PAYEE; 32],
                guardian_policy_root: GUARD,
                path: tree.opening(0).unwrap().0,
            },
        ],
        out_notes: [
            DrgPool5Note::standard(asset, 3 * UNIT, owner(SELLER), [0xD1; 24]),
            DrgPool5Note::standard(asset, 2 * UNIT, owner(PAYEE), [0xD2; 24]),
            DrgPool5Note::standard(asset, 0, owner(PAYEE), [0xD3; 24]),
        ],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: [0; 32],
    };
    let seller = Address::new_unique();
    let ledger = Ledger::release(operator.pubkey().to_bytes(), channel, effect, GENESIS, None);
    let mut release =
        Job::prove_release(route(spend_vk, seller.to_bytes(), 0x52), &spend, SolanaSecurityTier::Everyday80, 6, ledger)
            .unwrap();

    let buyer = ReceiptPqKey::from_xi(&[0x71; 32]);
    let agent = ReceiptPqKey::from_xi(&[0x72; 32]);
    let host = host_id(program.as_array(), &GENESIS);
    let grant = spend_grant(&buyer, &host, agent.pk(), Some(7), 4 * UNIT, NOW_UNIX_S + 600).unwrap();
    let buyer_pin = pin(buyer.pk());
    let mut purchases = PurchaseBook::default();
    let onward = |purchase: &Purchase| present(&agent, &grant, &host, purchase).unwrap();
    let past_cap = Purchase { offer: [0x33; 32], model_id: 7, order: [0x34; 32], amount: 5 * UNIT };
    let tag = onward(&past_cap);
    let over = release.approve_release(
        operator_key,
        &mut purchases,
        Some(Onward {
            host: &host,
            buyer: &buyer_pin,
            agent: agent.pk(),
            record: &grant,
            purchase: &past_cap,
            tag: &tag,
            now_unix_s: NOW_UNIX_S,
        }),
    );
    assert!(over.unwrap_err().to_string().contains("refused"));
    assert!(release.ledger().unwrap().approval.is_empty(), "a refused purchase is never approved");

    let purchase = Purchase { amount: 3 * UNIT, ..past_cap };
    let tag = onward(&purchase);
    let left = release
        .approve_release(
            operator_key,
            &mut purchases,
            Some(Onward {
                host: &host,
                buyer: &buyer_pin,
                agent: agent.pk(),
                record: &grant,
                purchase: &purchase,
                tag: &tag,
                now_unix_s: NOW_UNIX_S,
            }),
        )
        .unwrap();
    assert_eq!(left, Some(UNIT));
    settle(rpc, &release, &sponsor, &book);
    assert!(rpc.lock().chain.svm.get_account(&ticket).is_none(), "the release closed the ticket");
    assert_eq!(tickets(), 0);
    let book_after = SponsorBook::read(&book).unwrap();
    assert_eq!((book_after.approvals(), book_after.unresolved()), (2, 0));
    let (spent, _) = spend.build_statement_and_trace().unwrap();
    for nf in [spent.nf0, spent.nf1] {
        assert!(rpc.lock().chain.svm.get_account(&pool5_nullifier_pda(&program, &pool_id, &nf).0).is_some());
    }
}
