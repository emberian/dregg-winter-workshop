// SPDX-License-Identifier: AGPL-3.0-or-later
//! A direct encrypted projection buys one tick only after local verification.
//! Spined sees the cumulative voucher. It never sees the input, output or receipt.

mod bonsai_column;

use dark_pouw::stream_reinspire::{StreamReject, Q_STREAM};
use dreggference_node::{
    inference::{
        stream_query_from_bytes, Ptq1MatrixWorker, SecurityTier, StreamReinsPireClient,
        StreamReinsPireServer,
    },
    receipt_pq::ReceiptPqKey,
    settlement::{
        channel_payer, channel_verifier, release_commitment, SettlementBackend,
        SpinedSettlementBackend,
    },
    slot_clock::SlotClock,
    stream_dispute::{produce_signed_stream_receipt_from_scan, SignedStreamQueryAuth},
    verified_receipt::{
        sketch_verify_direct, ReceiptExpectation, VerifiedPayment, VerifiedReceipt,
    },
};
use dreggference_wire::{
    pay_channel::ChannelTerms,
    tab_voucher::merkle::{
        keccak256_block104, MerklePaywordPayer, MerklePaywordVerifier, MerkleTabVoucher,
        MERKLE_TICK_MAX_WIRE_BYTES, MERKLE_VOUCHER_MAX_WIRE_BYTES,
    },
};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    bushel_host::VaultOp,
    spined::{Spined, SpinedGenesis},
};
use dsig_mldsa::{ml_dsa_keygen_from_seed, MlDsaLevel};
use std::{net::TcpListener, path::Path};

const DOMAIN: [u8; 32] = [0x51; 32];
const CHANNEL: [u8; 32] = [0xCA; 32];
const PRICE: u64 = 7;

fn daemon(path: &Path) -> [SpinedSettlementBackend; 3] {
    let mut genesis = SpinedGenesis::new(DOMAIN, 0);
    genesis.nft_depth = 6;
    genesis.tct_log2_capacity = 8;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    // Each principal is the index its key names; the first controls the meta class.
    let mut ids = Vec::new();
    let backends = [10u8, 1, 2].map(|seed| {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        let id = genesis.enroll(pk.try_into().unwrap());
        ids.push(id);
        SpinedSettlementBackend::new(address, DOMAIN, id, sk)
    });
    genesis.controller = ids[0];
    if !path.exists() {
        Spined::create(path, &genesis).unwrap();
    }
    let path = path.to_owned();
    std::thread::spawn(move || Spined::open(&path).unwrap().serve(&listener).unwrap());
    backends
}

// The test client's payment policy. A VerifiedPayment binds the worker's signed
// receipt and the client's checked decryption to the same response.
fn pay(
    _accepted: VerifiedPayment,
    tree: &mut MerklePaywordPayer,
    meter: &mut MerklePaywordVerifier,
) {
    let mut wire = [0; MERKLE_TICK_MAX_WIRE_BYTES];
    let n = tree.next_tick().unwrap().write_wire_bytes(&mut wire);
    assert_eq!(meter.verify_wire_tick(&wire[..n]).unwrap(), 1);
}

#[test]
fn checked_projections_pay_once_and_replay_on_spined() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.drgspn");
    let [mut controller, mut payer, mut worker] = daemon(&path);
    let buyer = payer.account();
    let seller = worker.account();
    controller
        .submit(VaultOp::Credit {
            account: buyer,
            amount: 100,
        })
        .unwrap();
    let vault = payer.open_vault([1; 32], 80).unwrap();
    let release = [2; 32];
    let (mut tree, seg_root) = channel_payer(&DOMAIN, &vault, &CHANNEL, 6, 2, 8, [3; 32]).unwrap();
    let terms = ChannelTerms {
        channel_id: CHANNEL,
        payee: seller,
        seg_root,
        unit_price: PRICE,
        cap_ticks: 8,
        release_commit: release_commitment(&vault, &CHANNEL, &release, keccak256_block104),
        split_recipient: [0; 32],
        split_bps: 0,
        log2_len: 6,
        log2_chains: 2,
    };
    payer.open_channel(&vault, &terms).unwrap();
    let channel = worker.channel(&vault, &CHANNEL).unwrap().unwrap();
    assert_eq!(
        (channel.payee, channel.unit_price, channel.seg_root),
        (seller, PRICE, seg_root)
    );
    let mut meter = channel_verifier(&DOMAIN, &vault, &channel).unwrap();

    let matrix = Ptq1MatrixWorker::new(1, 128)
        .unwrap()
        .with_weight_tiles(bonsai_column::packed_weights())
        .unwrap();
    assert_eq!(matrix.weight_root().unwrap(), bonsai_column::ROOT);
    let weights = matrix.decode_int_weights().unwrap();
    let params = SecurityTier::Everyday80.stream_profile().params();
    let crs = [7; 32];
    let server = StreamReinsPireServer::setup(&params, &crs, 0, &matrix, 1).unwrap();
    let lp = &server.layer.public;
    let client_key = SigningKey::from_bytes(&[4; 32]);
    let worker_key = SigningKey::from_bytes(&[5; 32]);
    let pq = ReceiptPqKey::from_ed25519(&worker_key);
    let expected = ReceiptExpectation {
        expected_worker_pk: worker_key.verifying_key().to_bytes(),
        expected_model_id: 1,
        expected_matrix_idx: 0,
        expected_m_rows: 1,
        non_zero_mldsa44_pin: pq.pk_hash(),
        max_slot_skew: 0,
    };
    for seq in 1..=4 {
        let clock = SlotClock::manual(payer.now().unwrap());
        let client = StreamReinsPireClient::new(&params, &crs, 1).unwrap();
        let sketch = server.build_direct_sketch().unwrap();
        let x: Vec<i8> = (0..lp.k).map(|i| ((i >> seq) % 3) as i8 - 1).collect();
        let (wire, query, pending) = client.encrypt(lp, &x).unwrap();
        let auth = SignedStreamQueryAuth::sign(
            CHANNEL,
            seq,
            &query,
            client.upload(),
            clock.now(),
            PRICE,
            &client_key,
        )
        .unwrap();
        assert!(auth.verify());
        let received = stream_query_from_bytes(lp.layer, 1, lp.k, &wire).unwrap();
        let pre = server.prestage(client.upload()).unwrap();
        let (mut reply, scan) = server.respond(&received, &pre).unwrap();
        if seq == 2 {
            // Sign the changed answer. Its receipt passes, its arithmetic fails.
            reply.b_star[0] = (reply.b_star[0] + 1) % Q_STREAM;
        }
        let (signed, _) = produce_signed_stream_receipt_from_scan(
            CHANNEL,
            1,
            0,
            seq,
            clock.now(),
            PRICE,
            &received,
            client.upload(),
            &reply,
            &scan,
            &worker_key,
            &pq,
        )
        .unwrap();
        let receipt = VerifiedReceipt::verify(&signed, expected, &auth, &reply, &clock).unwrap();
        let checked = sketch_verify_direct(
            client.session(),
            pending,
            lp,
            &reply,
            &server.mask_public,
            &sketch,
        );
        if let Err(StreamReject::Direct) = checked {
            assert_eq!(seq, 2);
            assert!(sketch.is_retired());
            assert_eq!(client.sk_reads(), 0);
            assert_eq!((tree.ticks_emitted(), meter.highest_tick()), (1, 1));
            continue;
        }
        let (output, token) = checked.unwrap();
        assert_ne!(seq, 2);
        assert_eq!(client.sk_reads(), 1);
        assert_eq!(output.len(), 128);
        for (j, y) in output.iter().enumerate() {
            let exact: i64 = x
                .iter()
                .enumerate()
                .map(|(i, &v)| i64::from(v) * i64::from(weights[i * 128 + j]))
                .sum();
            assert_eq!(*y, exact);
        }
        pay(
            receipt.bind_decrypted_output(token).unwrap(),
            &mut tree,
            &mut meter,
        );
        if seq == 1 {
            let voucher = meter.cold_voucher().unwrap();
            assert_eq!(
                worker
                    .settle(&vault, &CHANNEL, &voucher, None)
                    .unwrap()
                    .paid,
                PRICE
            );
            assert!(worker.settle(&vault, &CHANNEL, &voucher, None).is_err());
        }
    }
    assert_eq!(worker.balance(&seller).unwrap(), PRICE);
    let claim = dir.path().join("worker.voucher");
    {
        let mut wire = [0; MERKLE_VOUCHER_MAX_WIRE_BYTES];
        let n = meter.cold_voucher().unwrap().write_wire_bytes(&mut wire);
        std::fs::write(&claim, &wire[..n]).unwrap();
    }
    drop((controller, payer, worker, meter, tree));

    // Recover into an independent daemon with the last acknowledged journal
    // and no shared live ledger. Only the worker file knows about ticks 2 and 3.
    let recovered = dir.path().join("recovered.drgspn");
    std::fs::copy(&path, &recovered).unwrap();
    let [_, mut payer, mut worker] = daemon(&recovered);
    let checkpoint = worker.channel(&vault, &CHANNEL).unwrap().unwrap();
    assert_eq!(checkpoint.settled_tick, 1);
    assert_eq!(worker.balance(&seller).unwrap(), PRICE);
    assert_eq!(payer.vault(&vault).unwrap().unwrap().reserved_balance, 49);
    let last = MerkleTabVoucher::from_wire_bytes(&std::fs::read(claim).unwrap()).unwrap();
    assert_eq!(last.tick, 3);
    let delta = worker
        .settle(&vault, &CHANNEL, &last, Some(release))
        .unwrap();
    assert_eq!((delta.ticks, delta.paid, delta.released), (2, 14, Some(35)));
    assert_eq!(payer.close_vault(&vault).unwrap(), 59);
    assert_eq!(worker.balance(&seller).unwrap(), 21);
    assert_eq!(payer.balance(&buyer).unwrap(), 79);

    let replay = Spined::open(&recovered).unwrap();
    let host = replay.host();
    let ledger = host.bushel_host().pay_vaults();
    assert_eq!((ledger.balance(&buyer), ledger.balance(&seller)), (79, 21));
    assert!(ledger.vault(&vault).is_none());
    assert_eq!(ledger.total_units(), 100);
}
