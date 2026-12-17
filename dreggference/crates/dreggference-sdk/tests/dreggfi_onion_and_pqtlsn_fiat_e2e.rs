// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end integration and adversarial tamper suite for the zero-correlation privacy rail:
//! 1. `dregg-onion` (`ML-KEM-768 + Decaf448`) 3-hop Sphinx/HORNET forward packet + `180 B`
//!    `AffineSurbEnvelope` blind relayer ingress (`0` IP-to-nullifier correlation) for gasless
//!    `Pool5JoinSplit`s and `ShieldedCoReceipt` swaps.
//! 2. Non-custodial Private Fiat / Web2 HTTPS -> Shielded `USDC` `CoReceipt` atomic settlement
//!    gated by `SemBusPredicateKind::PqTlsnFact` over `DRGLINK/BUS/v1` (`commit48`): the payer's
//!    bank confirmation `{"status":"COMPLETED","reference":...,"recipient_iban_hash":...,
//!    "amount_cents":150000,"currency":"USD",...}` is a `pqtlsn` receipt (the `fiat-payment`
//!    fixture, notarized by three seats with threshold two) whose response is read from its
//!    disclosed `SATS_0`. That disclosure is temporary: the witnessed-call proof replaces it.
//! 3. Refusals: another recipient, reference, currency, server, request line or seat set, an
//!    underpaid amount, an altered receipt, a discharge signed by an unpinned key, a replayed
//!    session, mid-path onion forward/SURB tagging, and same-tick onion packet replay.

use dregg_onion::hornet::{
    AffineBackwardPacket, AffineSurbMode, CompactForwardPacket, AFFINE_SURB_LEN_1MAC,
};
use dreggference_sdk::dreggfi_router::{
    audit_discovery_envelopes_privacy, draw_os_bytes, open_onion_blind_reply,
    seal_dreggfi_discovery_memo, seal_onion_blind_submission, verify_fiat_payment_receipt,
    ChainDomain, ChainShieldedPool, DreggFiClientWallet, DreggFiRouterError,
    GaslessInterchainRelayer, OnionBlindRelayerIngress, OnionBlindRouteKind, PqtlsnFiatPaymentSpec,
    PqtlsnSessionReplayGuard, ONION_DEFAULT_REPLY_PAYLOAD_LEN, ONION_SURB_BYTES_1MAC,
};
use dreggference_wire::coreceipt_flash::{
    coreceipt_fill_key, PartialFillCoReceipt, ShieldedCoReceiptTerms, SCHEMA_PQTLSN_ORACLE_V1,
};
use dreggference_wire::pool5::{pool5_nullifier, DrgPool5Note};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::sample_port_salt;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt;
use panzk_zktls::pqtlsn_receipt::{seat_key_digest, seat_key_pair, seat_sign, verify_receipt, NotarizedFact};
use panzk_zkvm::bushel_host::{
    table_digest, AnchorView, BushelHost, BushelId, Digest50, FloorChecker, MacKeyring, MetaState,
    OrderingDomain,
};
use panzk_zkvm::co_receipt::{
    assemble_co_receipt_turn, create_co_receipt_with_sem_bus, fill_co_receipt_with_sem_bus,
    pqtlsn_statement_commit48, AssembledCoReceipt, HolePredicate, SemBusDischargePayload,
    SemBusPredicateDischarge, SemBusPredicateKind, SemBusPredicatePin,
};
use panzk_zkvm::layerless_spine::{TurnEnvelope, TurnProof};
use panzk_zkvm::residual_membrane::{
    capture_membrane, BushelMembraneSpec, MembraneExpr, WordLcnfBinOp, WordLcnfShiftOp,
};

/// The `fiat-payment` fixture: a `pqtlsn-receipt/6` of
/// `GET /v1/transfers/tr_8KQ2M7` on `bank.test`, and its three seats' pins.
const FIAT_RECEIPT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/fiat-payment.pqtlsn"
));
const FIAT_PINS_HEX: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/fiat-payment.pins.hex"
));
/// The test server's root, the one trust anchor the fixture's chain validates to.
const FIAT_ROOT: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/fiat-payment.root.der"
));
/// The response's `recipient_iban_hash` (SHA3-256 of `DE44500105175407324931|MAKER-USDC-ESCROW`).
const MAKER_IBAN_HASH: &str = "696ec5e5334f190475425522233aa18134c9192c7c55b940e2bad8063a94edda";

fn fiat_pins() -> Vec<[u8; 32]> {
    FIAT_PINS_HEX
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| {
            let b: Vec<u8> = (0..32).map(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16).unwrap()).collect();
            b.try_into().unwrap()
        })
        .collect()
}

/// The escrow terms the `fiat-payment` fixture meets.
fn fiat_spec() -> PqtlsnFiatPaymentSpec {
    PqtlsnFiatPaymentSpec {
        server_name: "bank.test".to_string(),
        request_prefix: "GET /v1/transfers/".to_string(),
        expected_status: "COMPLETED".to_string(),
        expected_reference: "DREGG-ESCROW-7F3A".to_string(),
        expected_recipient_iban_hash: MAKER_IBAN_HASH.to_string(),
        expected_currency: "USD".to_string(),
        min_amount_cents: 150_000,         // $1,500.00 fiat payment required
        escrow_usdc_amount: 1_500_000_000, // 1,500.00 USDC shielded escrow
    }
}

/// The fixture's notarization time, from its signed statement.
fn fiat_time() -> u64 {
    verify_receipt(FIAT_RECEIPT, &fiat_pins()).expect("the fiat-payment fixture verifies").statement.core.time_unix
}

#[derive(Clone, Copy)]
struct AcceptFloor;
impl FloorChecker for AcceptFloor {
    fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        cert == floor
    }
}

fn make_bushel_host(profile: BinZkProfile) -> BushelHost<MacKeyring, AcceptFloor> {
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0u8; 50],
        controller: 101,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: panzk_zkvm::bushel_host::CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: Vec::new(),
        layout: [1u8; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    BushelHost::new(
        MacKeyring::new(),
        AcceptFloor,
        meta,
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_zk_profile(profile)
}

fn vault_caveat_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
    let tables = vec![vec![5, 10, 25, 50], vec![1, 2, 3, 5]];
    let masked_tier = MembraneExpr::bin_op(
        WordLcnfBinOp::And64,
        MembraneExpr::HiddenState(1),
        MembraneExpr::PubStatic(1),
    );
    let mult = MembraneExpr::lut_lookup(1, masked_tier);
    let dyn_fee = MembraneExpr::gamma(
        MembraneExpr::Hole(1),
        MembraneExpr::lut_lookup(0, MembraneExpr::Hole(2)),
        MembraneExpr::Const64(0),
    );
    let scaled_req = MembraneExpr::bin_op(WordLcnfBinOp::Mul64, MembraneExpr::Hole(0), mult);
    let debit = MembraneExpr::bin_op(WordLcnfBinOp::Add64, scaled_req, dyn_fee);
    let half_floor = MembraneExpr::shift_op(WordLcnfShiftOp::Lsr64, MembraneExpr::PubStatic(2), 1);
    let avail = MembraneExpr::bin_op(WordLcnfBinOp::Sub64, MembraneExpr::HiddenState(0), half_floor);
    let ok = MembraneExpr::bin_op(WordLcnfBinOp::Ltu64, debit.clone(), avail);
    let dead_arm = MembraneExpr::bin_op(
        WordLcnfBinOp::Xor64,
        MembraneExpr::lut_lookup(0, MembraneExpr::Const64(999)),
        MembraneExpr::HiddenState(0),
    );
    let policy_out = MembraneExpr::gamma(MembraneExpr::PubStatic(0), dead_arm, ok);
    let spec = BushelMembraneSpec {
        num_pub_static: 3,
        num_hidden_state: 2,
        num_holes: 3,
        outputs: vec![policy_out, debit],
    };
    (tables, spec)
}

#[test]
fn e2e_pqtlsn_fiat_https_to_shielded_usdc_coreceipt_via_180b_onion_surb() {
    let profile = BinZkProfile::Everyday80;

    // 1. The pinned `(2, 3)` notary seats, Maker & Taker wallets, DRGPOOL5 shielded USDC pool,
    //    BushelHost, and 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) blind ingress!
    let pins = fiat_pins();
    let notarized_at = fiat_time();
    let fiat_spec = fiat_spec();

    let usdc_asset = [0xAA; 32];
    let fiat_receipt_asset = [0xF1; 32]; // virtual accounting unit for fiat proof discharge
    let sol_chain = ChainDomain::Solana {
        cluster_genesis: [0x10; 32],
        program_id: [0x11; 32],
        pool_id: [0x12; 32],
    };
    let mut usdc_pool = ChainShieldedPool::new(sol_chain, 2).unwrap();

    let maker = DreggFiClientWallet::from_os_prf(None).unwrap();
    let taker = DreggFiClientWallet::from_os_prf(None).unwrap();
    let relayer_pubkey = [0x90; 32];
    let mut relayer =
        GaslessInterchainRelayer::new(relayer_pubkey, SolanaSecurityTier::Everyday80).unwrap();
    relayer.set_min_fee(usdc_asset, 100_000);

    // 2. Maker deposits shielded USDC into DRGPOOL5 and escrows 1,500.00 USDC into a typed
    //    ShieldedCoReceipt order + a BushelHost CoReceipt gated by `SemBusPredicateKind::PqTlsnFact`!
    let maker_dep = DrgPool5Note::standard(
        usdc_asset,
        1_600_000_000,
        maker.owner_root(),
        draw_os_bytes::<24>().unwrap(),
    );
    let (maker_dep_idx, _) = usdc_pool.deposit_note(maker_dep).unwrap();

    let sem_bus_pin = SemBusPredicatePin {
        bus_schema: SCHEMA_PQTLSN_ORACLE_V1,
        required_commit48: None,
        kind: SemBusPredicateKind::PqTlsnFact {
            seat_pins: pins.clone(),
            server_name: fiat_spec.server_name.as_bytes().to_vec(),
            trust_anchors: vec![FIAT_ROOT.to_vec()],
            expected_template: None,
            min_timestamp: notarized_at - 300,
            max_timestamp: notarized_at + 300,
        },
    };
    // The order links no `PQMMRA02` proof (no verifying key proves a pqtlsn fact on chain): the
    // fiat condition is the CoReceipt's `PqTlsnFact` pin below, which names the order by its id.
    let (maker_fill_secret, maker_nonce) = maker.derive_unlinkable_order_secrets(1).unwrap();
    let maker_terms = ShieldedCoReceiptTerms {
        sell_mint: usdc_asset,
        buy_mint: fiat_receipt_asset,
        total_sell: fiat_spec.escrow_usdc_amount,
        start_min_buy: fiat_spec.min_amount_cents,
        end_min_buy: fiat_spec.min_amount_cents,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 1_000,
        min_lot: fiat_spec.escrow_usdc_amount,
        receive_precommit: maker.owner_root(),
        owner_root: maker.owner_root(),
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: maker_nonce,
    };
    let (maker_sub, maker_change) = maker
        .build_gasless_coreceipt_submission(
            &usdc_pool,
            sol_chain,
            maker_dep,
            maker_dep_idx,
            maker_terms,
            maker_fill_secret,
            maker.descriptor(),
            relayer_pubkey,
            100_000,
            SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    assert_eq!(maker_change.amount, 99_900_000);
    let escrow_order = relayer
        .accept_and_submit_order(&mut usdc_pool, &maker_sub)
        .unwrap();

    // Build Maker's `BushelHost` `CoReceipt` pinned to `SemBusPredicateKind::PqTlsnFact`!
    let bushel_asset: BushelId = 0xA55E_00F1;
    let (tables, caveat_spec) = vault_caveat_spec();
    let cap_membrane =
        capture_membrane(&tables, &caveat_spec, &[0, 0x3, 100], &[2_000, 2], [3, 5, 7, 11])
            .expect("capture residual membrane");
    let mut salt_rng = XofRng::from_seed(draw_os_bytes::<32>().unwrap());
    let r_port = sample_port_salt(&mut salt_rng);
    let maker_co_receipt = create_co_receipt_with_sem_bus(
        101,
        7,
        1,
        digest50(b"fiat.maker.pre", &[&escrow_order.order_id]),
        digest50(b"fiat.maker.post", &[&escrow_order.order_id]),
        50_000,
        bushel_asset,
        100,
        200,
        &r_port,
        cap_membrane.vk_residual.clone(),
        Some(cap_membrane.c_membrane),
        HolePredicate::default(),
        Some(10),
        sem_bus_pin.clone(),
        profile,
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("Maker creates CoReceipt gated by SemBusPredicateKind::PqTlsnFact");

    // 3. Taker pays Maker $1,500.00 off-chain under the maker's reference, holds the pqtlsn
    //    receipt of the bank's confirmation, and discharges `PqTlsnFact` over `DRGLINK/BUS/v1`
    //    (`commit48`) with the receipt's fact: its signed message, chain and seat signatures.
    let payment = verify_fiat_payment_receipt(
        FIAT_RECEIPT,
        &pins,
        &[FIAT_ROOT.to_vec()],
        notarized_at - 300,
        notarized_at + 300,
        &fiat_spec,
    )
    .expect("the bank confirmation meets the escrow's terms");
    let commit48 = pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &payment.statement);
    let discharge = SemBusPredicateDischarge {
        commit48,
        payload: SemBusDischargePayload::PqTlsnFact(Box::new(payment.fact.clone())),
    };
    let taker_fill = fill_co_receipt_with_sem_bus(
        &maker_co_receipt,
        202,
        digest50(b"fiat.taker.pre", &[&escrow_order.order_id]),
        digest50(b"fiat.taker.post", &[&escrow_order.order_id]),
        120_000,
        bushel_asset,
        100,
        200,
        &r_port,
        &cap_membrane,
        &[100, 1, 2],
        discharge,
        draw_os_bytes::<32>().unwrap(),
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("Taker fills PqTlsnFact CoReceipt with verified commit48 discharge");

    let turn_env: TurnEnvelope = assemble_co_receipt_turn(
        maker_co_receipt.clone(),
        taker_fill,
        [0xAB; 50],
        1,
        1,
        10,
        50,
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("assemble PqTlsnFact CoReceipt turn");
    let TurnProof::CoReceipt(assembled) = &turn_env.proof else {
        panic!("expected TurnProof::CoReceipt");
    };
    let assembled_wire = assembled.to_wire_bytes();

    // 4. Taker submits the settlement bundle blindly through a 3-hop `dregg-onion`
    //    (`ML-KEM-768 + Decaf448`) circuit with an embedded `180 B` `AffineSurbEnvelope`!
    let mut onion_ingress = OnionBlindRelayerIngress::new(777);
    let cohort_id = 42u32;
    let tick_id = 10u64;
    let taker_circuit = onion_ingress
        .setup_client_circuit(cohort_id, 1, 256)
        .expect("3-hop ML-KEM-768 + Decaf448 onion setup");

    // Pack the blind settlement payload (AssembledCoReceipt wire bytes + Taker receive descriptor).
    let taker_desc = taker.descriptor();
    let mut blind_req = Vec::new();
    blind_req.extend_from_slice(&(assembled_wire.len() as u32).to_le_bytes());
    blind_req.extend_from_slice(&assembled_wire);
    blind_req.extend_from_slice(&taker_desc.owner_root);
    blind_req.extend_from_slice(&taker_desc.dir_id);
    blind_req.extend_from_slice(&taker_desc.ek_1024);

    let blind_env = seal_onion_blind_submission(
        &taker_circuit,
        onion_ingress.worker_public_key(),
        tick_id,
        OnionBlindRouteKind::PqtlsnFiatCoReceipt,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        &blind_req,
    )
    .expect("seal 3-hop onion submission + 180 B SURB");

    assert_eq!(
        blind_env.surb_wire_len, ONION_SURB_BYTES_1MAC,
        "AffineSurbEnvelope must be exact 180 B"
    );
    assert_eq!(ONION_SURB_BYTES_1MAC, 180);

    // Zero correlation check: neither taker's owner_root nor order_id nor commit48 appear on the
    // 3-hop forward wire packet!
    let fwd_wire = blind_env.packet.to_wire();
    assert!(!fwd_wire.windows(32).any(|w| w == taker_desc.owner_root));
    assert!(!fwd_wire.windows(32).any(|w| w == escrow_order.order_id));
    assert!(!fwd_wire.windows(48).any(|w| w == commit48));

    // 5. Blind Relayer / Settlement Host unwraps `R1 -> R2 -> R3` + hybrid worker payload with ZERO
    //    client IP, verifies the redacted TLS 1.3 payment confirmation + `DRGLINK/BUS/v1` `commit48`
    //    + TLS session replay guard + `BushelHost::accept_co_receipt`, and atomically releases the
    //    shielded `USDC` `BuyProceedsNote` into `usdc_pool`, returning the receipt over the `180 B` SURB!
    let mut bushel_host = make_bushel_host(profile);
    let mut replay_guard = PqtlsnSessionReplayGuard::new();

    let bwd_pkt = onion_ingress
        .process_blind_3hop(
            CompactForwardPacket::from_wire(&fwd_wire).unwrap(),
            |route, decrypted_req| {
                assert_eq!(route, OnionBlindRouteKind::PqtlsnFiatCoReceipt);
                let aw_len =
                    u32::from_le_bytes(decrypted_req[0..4].try_into().unwrap()) as usize;
                let decoded_co = AssembledCoReceipt::from_wire_bytes(&decrypted_req[4..4 + aw_len])
                    .map_err(|e| DreggFiRouterError::RelayerRejected(format!("wire decode: {e:?}")))?;
                let tail = &decrypted_req[4 + aw_len..];
                let recip_owner: [u8; 32] = tail[0..32].try_into().unwrap();
                let recip_dir: [u8; 32] = tail[32..64].try_into().unwrap();
                let recip_ek: [u8; 1568] = tail[64..64 + 1568].try_into().unwrap();

                // (a) Verify the bank confirmation receipt against the escrow's terms.
                let verified_fiat = verify_fiat_payment_receipt(
                    FIAT_RECEIPT,
                    &pins,
                    &[FIAT_ROOT.to_vec()],
                    notarized_at - 300,
                    notarized_at + 300,
                    &fiat_spec,
                )?;
                assert_eq!(verified_fiat.status, "COMPLETED");
                assert_eq!(verified_fiat.reference, "DREGG-ESCROW-7F3A");
                assert_eq!(verified_fiat.recipient_iban_hash, MAKER_IBAN_HASH);
                assert_eq!(verified_fiat.currency, "USD");
                assert_eq!(verified_fiat.amount_cents, 150_000);

                // (b) The discharge carries that receipt's signed statement.
                let dis = decoded_co
                    .fill
                    .sem_bus_discharge
                    .as_ref()
                    .ok_or_else(|| DreggFiRouterError::ZkTls("missing PqTlsnFact discharge".into()))?;
                let SemBusDischargePayload::PqTlsnFact(fact) = &dis.payload else {
                    return Err(DreggFiRouterError::ZkTls("wrong discharge kind".into()));
                };
                if **fact != verified_fiat.fact {
                    return Err(DreggFiRouterError::ZkTls("the discharge is not the receipt's statement".into()));
                }

                // (c) Verify TLS session freshness BEFORE mutating any ledger (`#32`: consume ONLY
                //     after BushelHost + pool settlement succeed, so failed validation never burns a session!).
                replay_guard.check_fresh(&verified_fiat.sid, &verified_fiat.transcript_id)?;

                // (d) Commit `AssembledCoReceipt` onto `BushelHost` (verifying `SemBusPredicateKind::PqTlsnFact`)!
                let sub = bushel_host
                    .accept_co_receipt(&decoded_co)
                    .map_err(|e| DreggFiRouterError::RelayerRejected(format!("BushelHost: {e:?}")))?;
                if sub.accepted().is_none() {
                    return Err(DreggFiRouterError::RelayerRejected(
                        "BushelHost did not accept CoReceipt".into(),
                    ));
                }

                // (e) Atomically consume Maker's escrowed DRGPOOL5 USDC CoReceipt note and mint
                //     Taker's shielded `BuyProceedsNote` (`1,500.00 USDC`) + `2,126 B` `DRGDISC2` memo!
                let fk = coreceipt_fill_key(&escrow_order.terms.app_tag(), &escrow_order.fill_secret);
                let escrow_nf = pool5_nullifier(
                    &fk,
                    &escrow_order.active_note.commitment(),
                    u64::from(escrow_order.active_leaf_idx),
                    &usdc_pool.pool_scope(),
                );
                let step = PartialFillCoReceipt::evaluate_step(
                    &escrow_order.terms,
                    &escrow_order.fill_secret,
                    escrow_order.active_note.amount,
                    fiat_spec.escrow_usdc_amount,
                    verified_fiat.amount_cents,
                    150,
                    &escrow_nf,
                )?;
                assert!(step.remainder_note.is_none());

                let cur_root = usdc_pool.current_root();
                let usdc_scope = usdc_pool.pool_scope();
                let taker_usdc_note = DrgPool5Note::standard(
                    usdc_asset,
                    fiat_spec.escrow_usdc_amount,
                    recip_owner,
                    draw_os_bytes::<24>()?,
                );
                let expected_leaf_idx = u64::from(usdc_pool.tree().len());
                let memo = seal_dreggfi_discovery_memo(
                    &recip_ek,
                    &recip_dir,
                    &usdc_scope,
                    &taker_usdc_note,
                    expected_leaf_idx,
                    b"pqtlsn-fiat-usdc",
                )?;
                let pool_snap = usdc_pool.clone();
                let commit_res = (|| -> Result<(u32, DrgPool5Note), DreggFiRouterError> {
                    usdc_pool.consume_coreceipt_note(
                        &cur_root,
                        escrow_nf,
                        &usdc_asset,
                        fiat_spec.escrow_usdc_amount,
                        None,
                    )?;
                    let settled = usdc_pool.settle_shielded_proceeds(&usdc_asset, &[taker_usdc_note])?;
                    Ok(settled[0])
                })();
                let (leaf_idx, settled_note) = match commit_res {
                    Ok(v) => v,
                    Err(e) => {
                        usdc_pool = pool_snap;
                        return Err(e);
                    }
                };
                usdc_pool.publish_memo(memo);
                // Atomically commit TLS session replay consumption AFTER all ledger mutations succeeded!
                replay_guard.consume(verified_fiat.sid, verified_fiat.transcript_id)?;

                // Return settled receipt bytes to be sealed into Taker's `180 B` `AffineSurbEnvelope`!
                let mut receipt_out = Vec::with_capacity(4 + 32 + 48);
                receipt_out.extend_from_slice(&leaf_idx.to_le_bytes());
                receipt_out.extend_from_slice(&settled_note.commitment());
                receipt_out.extend_from_slice(&dis.commit48);
                Ok(receipt_out)
            },
        )
        .expect("3-hop onion unwrap + pqtlsn fiat settlement + 180 B SURB reply seal");

    // 6. Taker opens the `AffineBackwardPacket` over his `180 B` SURB state and syncs his new
    //    shielded `1,500.00 USDC` `BuyProceedsNote` via `DRGDISC2` FMD!
    let bwd_wire = bwd_pkt.to_wire();
    let bwd_decoded = AffineBackwardPacket::from_wire(AffineSurbMode::SingleMac, &bwd_wire).unwrap();
    let reply_bytes =
        open_onion_blind_reply(&taker_circuit, &blind_env.surb_state, &bwd_decoded)
            .expect("Taker opens 180 B SURB reply");
    assert_eq!(reply_bytes.len(), 4 + 32 + 48);
    let settled_leaf_idx = u32::from_le_bytes(reply_bytes[0..4].try_into().unwrap());
    let settled_cm: [u8; 32] = reply_bytes[4..36].try_into().unwrap();
    let echoed_commit48: [u8; 48] = reply_bytes[36..84].try_into().unwrap();
    assert_eq!(echoed_commit48, commit48);
    assert!(bushel_host.verify_log());

    let memo_refs: Vec<&[u8]> = usdc_pool
        .published_memos()
        .iter()
        .map(Vec::as_slice)
        .collect();
    let (all_2126, zero_dir_leak) =
        audit_discovery_envelopes_privacy(&taker.dir_id(), &memo_refs);
    assert!(all_2126);
    assert!(zero_dir_leak);
    assert_eq!(
        usdc_pool.published_memos()[0].len(),
        NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
    );

    let taker_sync = taker.scan_chain_memos_fmd(&usdc_pool, &memo_refs);
    assert_eq!(taker_sync.discovered_notes.len(), 1);
    assert_eq!(taker_sync.discovered_notes[0].note.amount, 1_500_000_000);
    assert_eq!(taker_sync.discovered_notes[0].note.asset_id, usdc_asset);
    assert_eq!(taker_sync.discovered_notes[0].commitment, settled_cm);
    assert_eq!(
        taker_sync.discovered_notes[0].leaf_idx,
        u64::from(settled_leaf_idx)
    );

    // 7. Replayed TLS session MUST be rejected on a second escrow attempt!
    assert!(
        matches!(
            replay_guard.consume(payment.sid, payment.transcript_id),
            Err(DreggFiRouterError::TamperDetected(_))
        ),
        "replayed TLS 1.3 session MUST be rejected"
    );
}

#[test]
fn pqtlsn_fiat_refusals_other_terms_seats_altered_receipt_unpinned_discharge_and_replay() {
    let profile = BinZkProfile::Everyday80;
    let pins = fiat_pins();
    let at = fiat_time();
    let spec = fiat_spec();
    let roots = vec![FIAT_ROOT.to_vec()];
    let check = |receipt: &[u8], pins: &[[u8; 32]], lo: u64, hi: u64, spec: &PqtlsnFiatPaymentSpec| {
        verify_fiat_payment_receipt(receipt, pins, &roots, lo, hi, spec)
    };
    let payment = check(FIAT_RECEIPT, &pins, at - 300, at + 300, &spec).expect("the fixture meets its terms");
    let refused_with = |r: Result<_, DreggFiRouterError>, needle: &str| match r {
        Err(DreggFiRouterError::ZkTls(msg)) => assert!(msg.contains(needle), "expected {needle:?} in {msg:?}"),
        other => panic!("expected a refusal naming {needle:?}, got {other:?}"),
    };

    // The confirmation's terms: each field the escrow names must be the response's.
    let with = |f: &dyn Fn(&mut PqtlsnFiatPaymentSpec)| {
        let mut s = spec.clone();
        f(&mut s);
        check(FIAT_RECEIPT, &pins, at - 300, at + 300, &s)
    };
    refused_with(with(&|s| s.expected_recipient_iban_hash = "00".repeat(32)), "recipient_iban_hash");
    refused_with(with(&|s| s.expected_reference = "DREGG-ESCROW-0000".into()), "reference");
    refused_with(with(&|s| s.expected_currency = "EUR".into()), "currency");
    refused_with(with(&|s| s.expected_status = "PENDING".into()), "status");
    refused_with(with(&|s| s.min_amount_cents = 150_001), "underpaid");
    refused_with(with(&|s| s.request_prefix = "GET /v1/accounts/".into()), "request line");

    // The session: another server, a window that excludes the notarization, other seats.
    refused_with(with(&|s| s.server_name = "otc.test".into()), "another server");
    refused_with(check(FIAT_RECEIPT, &pins, at + 1, at + 300, &spec), "window");
    let other_pins: Vec<[u8; 32]> = (0..3u8).map(|i| seat_key_digest(&seat_key_pair(&[0x11 * (i + 1); 32]).0)).collect();
    refused_with(check(FIAT_RECEIPT, &other_pins, at - 300, at + 300, &spec), "pqtlsn payment receipt");
    // No root, or a root the chain does not lead to.
    let under = |roots: &[Vec<u8>]| verify_fiat_payment_receipt(FIAT_RECEIPT, &pins, roots, at - 300, at + 300, &spec);
    refused_with(under(&[]), "chain");
    let otc_root = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.root.der"
    ));
    refused_with(under(&[otc_root.to_vec()]), "chain");

    // An altered response record, or a receipt that keeps only one seat's signature, is refused.
    let original = Receipt::from_bytes(FIAT_RECEIPT).expect("the fixture parses");
    let mut altered = original.clone();
    altered.response_records[0][10] ^= 1;
    refused_with(check(&altered.to_bytes(), &pins, at - 300, at + 300, &spec), "pqtlsn payment receipt");
    let mut one_seat = original.clone();
    one_seat.signatures.truncate(1);
    refused_with(check(&one_seat.to_bytes(), &pins, at - 300, at + 300, &spec), "pqtlsn payment receipt");

    // `PqTlsnFact`: the receipt's fact discharges a pin naming the bank under the fixture's root;
    // not under another fixture's root or for another name, and a signature by a key that is not
    // the seat's pinned key does not.
    let pin_for = |name: &str, root: &[u8]| SemBusPredicatePin {
        bus_schema: SCHEMA_PQTLSN_ORACLE_V1,
        required_commit48: None,
        kind: SemBusPredicateKind::PqTlsnFact {
            seat_pins: pins.clone(),
            server_name: name.as_bytes().to_vec(),
            trust_anchors: vec![root.to_vec()],
            expected_template: None,
            min_timestamp: at - 300,
            max_timestamp: at + 300,
        },
    };
    let pin = pin_for("bank.test", FIAT_ROOT);
    let discharge = |signatures: Vec<_>| SemBusPredicateDischarge {
        commit48: pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &payment.statement),
        payload: SemBusDischargePayload::PqTlsnFact(Box::new(NotarizedFact { signatures, ..payment.fact.clone() })),
    };
    discharge(payment.fact.signatures.clone()).verify(&pin, 100, profile).expect("the receipt's fact discharges the pin");
    assert!(discharge(payment.fact.signatures.clone()).verify(&pin_for("bank.test", otc_root), 100, profile).is_err());
    assert!(discharge(payment.fact.signatures.clone()).verify(&pin_for("otc.test", FIAT_ROOT), 100, profile).is_err());
    let (other_pk, other_sk) = seat_key_pair(&[0x77; 32]);
    let mut unpinned = payment.fact.signatures.clone();
    let seat = unpinned[0].seat;
    unpinned[0] = seat_sign(seat, &other_pk, &other_sk, &payment.statement).unwrap();
    assert!(
        discharge(unpinned).verify(&pin, 100, profile).is_err(),
        "a signature under a key that is not the seat's pinned key must not discharge PqTlsnFact"
    );

    // Replayed session (same `sid` or same `transcript_id`) is refused.
    let mut replay_guard = PqtlsnSessionReplayGuard::new();
    replay_guard.consume(payment.sid, payment.transcript_id).unwrap();
    assert!(
        matches!(replay_guard.consume(payment.sid, [0x99; 32]), Err(DreggFiRouterError::TamperDetected(_))),
        "replayed TLS session sid MUST be rejected"
    );
    assert!(
        matches!(replay_guard.consume([0x88; 32], payment.transcript_id), Err(DreggFiRouterError::TamperDetected(_))),
        "replayed TLS transcript_id MUST be rejected"
    );
}

#[test]
fn dregg_onion_180b_surb_blind_relayer_ingress_joinsplit_swap_and_tamper_refuters() {
    let mut ingress = OnionBlindRelayerIngress::new(777);
    let circuit = ingress.setup_client_circuit(7, 1, 256).unwrap();

    // 1. Blind JoinSplit submission through 3-hop onion + 180 B SURB reply!
    let js_req = br#"{"route":"joinsplit","settlement_mode":"layerless_spine","nf0":"aa"}"#;
    let js_env = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        1,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        js_req,
    )
    .unwrap();
    assert_eq!(js_env.surb_wire_len, AFFINE_SURB_LEN_1MAC);
    assert_eq!(js_env.surb_wire_len, 180);

    // Clone packet BEFORE submitting to test same-tick replay rejection!
    let replay_pkt = js_env.packet.clone();

    let bwd = ingress
        .process_blind_3hop(js_env.packet, |route, body| {
            assert_eq!(route, OnionBlindRouteKind::JoinSplit);
            assert_eq!(body, js_req);
            Ok(br#"{"tx_signature":"5fakeSigOk","poi_verified":true}"#.to_vec())
        })
        .unwrap();
    let reply = open_onion_blind_reply(&circuit, &js_env.surb_state, &bwd).unwrap();
    assert_eq!(
        reply,
        br#"{"tx_signature":"5fakeSigOk","poi_verified":true}"#
    );

    // 2. Same-tick forward packet replay MUST be rejected (DuplicateSlotInTick)!
    let replay_err = ingress.process_blind_3hop(replay_pkt, |_r, _b| Ok(Vec::new()));
    assert!(
        replay_err.is_err(),
        "replayed onion forward packet in the same tick MUST be rejected"
    );

    // 3. Mid-path forward packet active-tagging tamper MUST be rejected at hop 0!
    let swap_req = br#"{"route":"swap","sell_asset":"usdc","buy_asset":"wsol"}"#;
    let mut tampered_env = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        2,
        OnionBlindRouteKind::CoReceiptSwap,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        swap_req,
    )
    .unwrap();
    tampered_env.packet.payload[17] ^= 0x80;
    assert!(
        ingress
            .process_blind_3hop(tampered_env.packet, |_r, _b| Ok(Vec::new()))
            .is_err(),
        "tampered 3-hop onion forward packet MUST be rejected by Poly1305 active-tagging check"
    );

    // 4. Honest CoReceipt swap on tick 3 succeeds; tampering backward 180 B SURB reply MUST fail!
    let honest_swap = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        3,
        OnionBlindRouteKind::CoReceiptSwap,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        swap_req,
    )
    .unwrap();
    let mut bwd_swap = ingress
        .process_blind_3hop(honest_swap.packet, |route, body| {
            assert_eq!(route, OnionBlindRouteKind::CoReceiptSwap);
            assert_eq!(body, swap_req);
            Ok(br#"{"tx_signature":"5swapOk","buy_delivered":"80000000"}"#.to_vec())
        })
        .unwrap();
    let ok_swap_reply =
        open_onion_blind_reply(&circuit, &honest_swap.surb_state, &bwd_swap).unwrap();
    assert_eq!(
        ok_swap_reply,
        br#"{"tx_signature":"5swapOk","buy_delivered":"80000000"}"#
    );

    // Flipping 1 bit in the returned 180 B SURB ciphertext MUST fail SIV-AEAD authentication!
    bwd_swap.payload[0] ^= 0x01;
    assert!(
        open_onion_blind_reply(&circuit, &honest_swap.surb_state, &bwd_swap).is_err(),
        "tampered 180 B SURB reply payload MUST fail SIV-AEAD verification"
    );

    // 5. Tick-alternation replay attack `A(t1) -> B(t2) -> A(t1)` MUST be rejected (`#6`)
    //    AND handler MUST NOT be invoked on the replayed packet!
    let pkt_a = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        10,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        b"packet-A-tick-10",
    )
    .unwrap();
    let pkt_a_replay = pkt_a.packet.clone();
    let pkt_b = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        11,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        b"packet-B-tick-11",
    )
    .unwrap();
    ingress
        .process_blind_3hop(pkt_a.packet, |_r, _b| Ok(b"ok-A".to_vec()))
        .unwrap();
    ingress
        .process_blind_3hop(pkt_b.packet, |_r, _b| Ok(b"ok-B".to_vec()))
        .unwrap();
    let mut replay_handler_called = false;
    let alt_replay_err = ingress.process_blind_3hop(pkt_a_replay, |_r, _b| {
        replay_handler_called = true;
        Ok(b"should-not-run".to_vec())
    });
    assert!(
        alt_replay_err.is_err() && !replay_handler_called,
        "A(t1) -> B(t2) -> A(t1) tick-alternation replay MUST be rejected without invoking handler"
    );

    // 6. Direct `worker_sealed` duplicate replay (`#6`) MUST be rejected, including after tick alternation!
    let (surb_ws, _) =
        circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 20, ONION_DEFAULT_REPLY_PAYLOAD_LEN);
    let surb_ws_bytes = surb_ws.to_bytes();
    let mut ws_inner = Vec::new();
    ws_inner.extend_from_slice(dreggference_sdk::dreggfi_router::ONION_BLIND_MAGIC);
    ws_inner.push(OnionBlindRouteKind::CoReceiptSwap as u8);
    ws_inner.push(AffineSurbMode::SingleMac as u8);
    ws_inner.extend_from_slice(&(ONION_DEFAULT_REPLY_PAYLOAD_LEN as u32).to_le_bytes());
    ws_inner.extend_from_slice(&surb_ws_bytes);
    ws_inner.extend_from_slice(&(4u32).to_le_bytes());
    ws_inner.extend_from_slice(b"ws20");
    let ws_ct = dregg_onion::hornet::seal_worker_payload_anonymous(
        ingress.worker_public_key(),
        20,
        circuit.cohort_id,
        &ws_inner,
    )
    .unwrap();
    assert!(ingress.unwrap_worker_sealed(20, circuit.cohort_id, &ws_ct).is_ok());
    assert!(
        ingress.unwrap_worker_sealed(20, circuit.cohort_id, &ws_ct).is_err(),
        "duplicate worker_sealed packet MUST be rejected by sliding replay ring"
    );

    // 7. Oversized `reply_payload_len = u32::MAX` (`#7`) MUST be rejected during decode BEFORE allocation!
    let mut huge_inner = ws_inner.clone();
    huge_inner[10..14].copy_from_slice(&u32::MAX.to_le_bytes());
    let huge_ct = dregg_onion::hornet::seal_worker_payload_anonymous(
        ingress.worker_public_key(),
        21,
        circuit.cohort_id,
        &huge_inner,
    )
    .unwrap();
    assert!(
        ingress.unwrap_worker_sealed(21, circuit.cohort_id, &huge_ct).is_err(),
        "reply_payload_len = u32::MAX MUST be rejected before allocation or handler execution"
    );
}
