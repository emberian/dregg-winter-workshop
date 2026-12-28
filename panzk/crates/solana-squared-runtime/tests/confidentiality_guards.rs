// SPDX-License-Identifier: AGPL-3.0-or-later
//! Confidentiality, ticket-reuse, watchtower-conviction, and flow-order expiry guards
//! driven through public `NodeCore` wire messages and `book::assemble`.

use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address as PaymentAddress, Wallet};
use dsig_solana_wire::samasika::Tip;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Hash, NoteRecord};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, flow_ciphertext_digest};
use panzk_zkvm::solana_squared::slot_encrypt::{SingleUseTicketEnvelope, TicketLease, TicketName};
use panzk_zkvm::solana_squared::step::{Keys, wide};
use panzk_zkvm::solana_squared::{Deposit, NATIVE, solana_key};
use solana_squared_runtime::book::{
    DeskState, Draft, Entry, Env, PublicItem, PublicPart, address_of, assemble,
};
use solana_squared_runtime::cli::{GeneratedCluster, KeygenOptions, generate_cluster_configs};
use solana_squared_runtime::config::{
    NetworkManifest, RoleConfig, decode_hex_exact, load_ed25519_signing_key,
};
use solana_squared_runtime::core::{Block, NodeCore, NodeEffect, NodeIn, signed_block};
use solana_squared_runtime::demo_seed::admitted_order;
use solana_squared_runtime::l1::{
    BridgeHandoffWire, EpochTable, L1VaultSnapshot, Stake, Voter, execution_name, table_of,
};
use solana_squared_runtime::tickets::number as ticket_number;
use solana_squared_runtime::wal::{Wal, WalRecord};
use solana_squared_runtime::wire::{
    MempoolAction, PeerId, RpcRequest, ShieldedRecordWire, WireMsg, WsEvent, encode_availability,
    encode_blind_batch,
};

const BOND: u64 = 1_000_000_000_000;

/// A committee member must refuse a `ProposeBlind` message naming a single-use GGM ticket
/// `(slab_id, ticket_j)` whose keys were already given out in its durable WAL (`GgmTicketsUsed`),
/// even when the envelope's ciphertext is too short to be sealed to this seat (so `Tickets::sealed_to`
/// returns `None` and `column` is skipped), while accepting an unused ticket from the same slab
/// owned by the exact same key.
#[test]
fn committee_refuses_reused_ggm_ticket_in_proposal() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 8,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();

    let vault = made.manifest.vault_address().unwrap();
    let member_sks: Vec<SigningKey> = (0..4)
        .map(|i| {
            let cfg = RoleConfig::load(&made.committee[i]).unwrap();
            load_ed25519_signing_key(cfg.secret_key_file.unwrap()).unwrap()
        })
        .collect();
    // Hold one owner signing key across both tickets so only `ticket_j` varies between
    // the refused reused case (0) and the accepted positive control (1).
    let owner_sk = SigningKey::from_bytes(&[0x70; 32]);
    let owner_pk = owner_sk.verifying_key().to_bytes();

    let make_envelope_proposal = |node: &NodeCore, ticket_j: u32| -> WireMsg {
        let name = TicketName { vault, epoch: 0, slab_id: 0, ticket_j };
        let lease_msg = name.lease_word(&owner_pk);
        let lease = TicketLease {
            owner: owner_pk,
            signatures: (0..3u32)
                .map(|i| (i, member_sks[i as usize].sign(&lease_msg).to_bytes()))
                .collect(),
        };
        // Short 32-byte ciphertext so `Tickets::sealed_to` returns `None`, isolating the durable
        // `ggm_used` check in `Committee::may_take`.
        let env = SingleUseTicketEnvelope {
            epoch: 0,
            slab_id: 0,
            ticket_j,
            blind_token: None,
            ciphertext: vec![42; 32],
            owned: None,
        }
        .owned_by(vault, lease, |m| owner_sk.sign(m).to_bytes());

        let item = PublicItem::from(MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(env.to_bytes()),
            payer_pubkey_hex: None,
            fee: 0,
            fee_signature_hex: None,
        });
        let public = PublicPart {
            slot: 1,
            items: vec![item],
            open_tickets: vec![ticket_number((0, ticket_j))],
            ..PublicPart::default()
        }
        .to_bytes();
        let lane = node.committee().lane(0, 0);
        let (batch, avail) =
            BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&public)).unwrap();
        WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&batch)),
            availability_wire_hex: hex::encode(encode_availability(&avail)),
            valid_polka_hex: None,
            public_hex: Some(public.to_vec().into()),
        }
    };

    let wal_dir = dir.path().join("wal-c0");
    {
        let (mut wal, _) = Wal::open(&wal_dir).unwrap();
        wal.append(&WalRecord::GgmTicketsUsed { runs: vec![(0, 0, 0)] }).unwrap();
    }
    let cfg = RoleConfig { wal_dir, ..RoleConfig::load(&made.committee[0]).unwrap() };
    let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();

    // Ticket (0, 0) was already released in WAL: must refuse before casting any vote.
    let reused = make_envelope_proposal(&node, 0);
    let err = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: reused }).unwrap_err();
    assert!(err.contains("were given out before"), "reused ticket must be refused: {err}");

    // Positive control: unused ticket (0, 1) on the same slab is accepted and emits `CastVote`.
    let fresh = make_envelope_proposal(&node, 1);
    let out = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: fresh }).unwrap();
    assert!(
        matches!(&out[..], [NodeEffect::Send { to: PeerId::Sequencer, msg: WireMsg::CastVote { .. } }]),
        "unused ticket must emit CastVote: {out:?}"
    );
}

struct OfferSpec {
    sell: bool,
    lots: u64,
    tick: u8,
    until: u64,
}

struct MiniTrader {
    sk: [u8; 32],
    wallet: Wallet,
    nonce: u8,
}

impl MiniTrader {
    fn new(i: u8) -> Self {
        let sk = [0x20 + i; 32];
        Self { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), nonce: 0 }
    }

    fn payee(&mut self) -> PaymentAddress {
        self.nonce += 1;
        self.wallet.address(&self.wallet.index(&[self.nonce; 8]))
    }

    fn note_of(&self, records: &[ShieldedRecordWire], asset: u64) -> amm::Owned {
        for r in records {
            let of = NoteRecord {
                kem: Box::new(decode_hex_exact("ciphertext_hex", &r.ciphertext_hex).unwrap()),
                body: decode_hex_exact("body_hex", &r.body_hex).unwrap(),
                cm: decode_hex_exact("commitment_hex", &r.commitment_hex).unwrap(),
            };
            if let Some(o) = of.open(&self.wallet, &self.sk)
                && o.note.asset_id == amm::note_asset(asset)
            {
                return o;
            }
        }
        panic!("no shielded note found for asset {asset}");
    }

    fn offer(
        &mut self,
        env: &Env,
        state: &DeskState,
        records: &[ShieldedRecordWire],
        spec: OfferSpec,
    ) -> (MempoolAction, Hash) {
        let p = env.pool.as_ref().unwrap();
        let usd = p.shielded.asset;
        let gives = if spec.sell { usd } else { NATIVE };
        let owned = self.note_of(records, gives);
        let side = if spec.sell { FlowSide::Sell } else { FlowSide::Buy };
        let collateral_per_lot = p.ladder.collateral(side, spec.tick).unwrap();
        let amount = spec.lots * collateral_per_lot;
        let venue_id = address_of(&p.pool);
        let key = p.flow_key.as_ref().unwrap();
        let to = self.payee();
        let back = self.payee();
        let m = self.nonce;
        let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[m; 32]).unwrap();
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap = KeeperFillCap {
            venue_id,
            spec: FlowOrderSpec { side, lot_qty: spec.lots, limit_tick: spec.tick },
            collateral_per_lot,
            amount,
            owner: paid.owner_root,
            salt: [m ^ 0x33; 24],
            to: payee,
        };
        let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(usd));
        payout_rec.cm = escrow.commitment();
        let third = cap.third_output(&escrow, p.shielded.on_l1()).unwrap();
        let (change, kept) =
            amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[m ^ 0x80; 32])
                .unwrap();
        let made: [DrgPool5Note; 3] = [escrow, change, third];
        let (ct, admission) = admitted_order(p, key, &cap, env.profile()).unwrap();
        let notes = state.notes.as_ref().unwrap();
        let spend = notes
            .escrow(&owned, made, spec.until, flow_ciphertext_digest(&ct), env.profile(), [m; 32])
            .unwrap()
            .spend;
        let to_wire = |r: NoteRecord| ShieldedRecordWire {
            commitment_hex: hex::encode(r.cm),
            leaf_index: 0,
            ciphertext_hex: hex::encode(&*r.kem),
            body_hex: hex::encode(r.body),
            sealed_hex: None,
        };
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until: spec.until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct),
            flow_admit_hex: Some(admission),
            payout: to_wire(payout_rec),
            change: Some(to_wire(kept)),
            keeper_cap_hex: None,
            crowd: FlowOrderCrowd::Private,
        };
        (action, escrow.commitment())
    }
}

struct FlowFixture {
    dir: tempfile::TempDir,
    made: GeneratedCluster,
    seq_env: Env,
    pre: DeskState,
    t0: MiniTrader,
    t1: MiniTrader,
    t2: MiniTrader,
}

fn funded_flow_fixture() -> FlowFixture {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: true,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &made.manifest;
    let mut seq_env = Env::new(m, None, &dir.path().join("env-seq")).unwrap();
    seq_env.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let pool = seq_env.pool.clone().unwrap();
    let genesis = DeskState::genesis(&seq_env, m).unwrap();

    // Batch 0: fund faucet + pool accounts via L1 deposits.
    let mut t0 = MiniTrader::new(0);
    let mut t1 = MiniTrader::new(1);
    let mut t2 = MiniTrader::new(2);
    let entries = vec![
        Entry { of: Deposit::value(1 << 44, solana_key(&pool.faucet)), brings: vec![] },
        Entry {
            of: Deposit::value(
                m.genesis_pool.as_ref().unwrap().pool_lamports,
                solana_key(&address_of(&pool.pool)),
            ),
            brings: vec![],
        },
    ];
    let dep_pub = PublicPart {
        slot: 1,
        inbox: genesis.ledger.inbox,
        deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
        ..PublicPart::default()
    };
    let after_dep = assemble(&mut seq_env, &genesis, &dep_pub, &[], true).unwrap().after;

    // Batch 1: mint three traders' shielded notes via ShieldedFaucet
    // (three non-public orders satisfy the K=3 crowd bound when summed).
    let mut draft = Draft::new(&mut seq_env, &after_dep, &[]).unwrap();
    let mut fund_items = Vec::new();
    for (i, t) in [&mut t0, &mut t1, &mut t2].into_iter().enumerate() {
        let act = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.payee().0) };
        let item = draft.item(&seq_env, act, Some(hex::encode([3u8 + i as u8; 32]))).unwrap();
        draft.offer(&mut seq_env, item.clone()).unwrap();
        fund_items.push(item);
    }
    let fund_pub = PublicPart {
        slot: 2,
        inbox: after_dep.ledger.inbox,
        items: fund_items,
        ..PublicPart::default()
    };
    let funded = assemble(&mut seq_env, &after_dep, &fund_pub, &[], true).unwrap();
    assert!(funded.results.iter().all(Result::is_ok), "{:?}", funded.results);
    FlowFixture { dir, made, seq_env, pre: funded.after, t0, t1, t2 }
}

/// `book::assemble` must refuse a `FlowCurveOrder` whose `until` slot is strictly before the batch
/// slot (`until == slot - 1`), while accepting an order at the exact boundary (`until == slot`).
#[test]
fn flow_order_refuses_expired_until_slot() {
    let mut fx = funded_flow_fixture();
    let next_slot = fx.pre.tip.slot + 1;
    let records = fx.pre.records.pool.clone();

    let (expired_order, _) = fx.t0.offer(
        &fx.seq_env,
        &fx.pre,
        &records,
        OfferSpec { sell: false, lots: 10, tick: 64, until: next_slot - 1 },
    );
    let exp_pub = PublicPart {
        slot: next_slot,
        inbox: fx.pre.ledger.inbox,
        items: vec![PublicItem::from(expired_order)],
        ..PublicPart::default()
    };
    let exp_res = assemble(&mut fx.seq_env, &fx.pre, &exp_pub, &[], false).unwrap();
    assert_eq!(exp_res.results.len(), 1);
    let exp_err = exp_res.results[0].as_ref().unwrap_err();
    assert!(
        exp_err.contains("an offer past its last slot"),
        "expired flow order must be refused: {exp_err}"
    );

    // Positive control: exact boundary `until == slot` is accepted.
    let (ok_order, _) = fx.t0.offer(
        &fx.seq_env,
        &fx.pre,
        &records,
        OfferSpec { sell: false, lots: 10, tick: 64, until: next_slot },
    );
    let ok_pub = PublicPart {
        slot: next_slot,
        inbox: fx.pre.ledger.inbox,
        items: vec![PublicItem::from(ok_order)],
        ..PublicPart::default()
    };
    let ok_res = assemble(&mut fx.seq_env, &fx.pre, &ok_pub, &[], false).unwrap();
    assert!(ok_res.results[0].is_ok(), "order with until == slot must be accepted: {:?}", ok_res.results);
}

/// A committee member must refuse a `ProposeBlind` whose flow sum covers three orders when
/// one of its escrow commitments is already recorded in `WalRecord::FlowOrdersOpened`, while a
/// clean WAL accepts the exact same three-order proposal and emits `CastVote`.
#[test]
fn committee_refuses_reopened_flow_order_escrow() {
    let mut fx = funded_flow_fixture();
    let next_slot = fx.pre.tip.slot + 1;
    let records = fx.pre.records.pool.clone();

    let (ok_buy, buy_cm) = fx.t0.offer(
        &fx.seq_env,
        &fx.pre,
        &records,
        OfferSpec { sell: false, lots: 10, tick: 64, until: next_slot },
    );
    let (ok_sell, _) = fx.t1.offer(
        &fx.seq_env,
        &fx.pre,
        &records,
        OfferSpec { sell: true, lots: 10, tick: 64, until: next_slot },
    );
    let (ok_buy2, _) = fx.t2.offer(
        &fx.seq_env,
        &fx.pre,
        &records,
        OfferSpec { sell: false, lots: 10, tick: 64, until: next_slot },
    );

    // `NodeCore::open_from` installs the supplied `DeskState` as `c.genesis`, and
    // `Committee::may_take` runs `check_unopened` when `c.genesis.seq == seq` (seq 0 for
    // `lane(0, 0)`). Re-anchoring `pre` at `seq = 0` lets `lane(0, 0)` validate all three orders
    // against the funded shielded pool state without requiring prior locked certificates.
    let mut pre_at_0 = fx.pre.clone();
    pre_at_0.seq = 0;
    let flow_pub = PublicPart {
        slot: next_slot,
        inbox: pre_at_0.ledger.inbox,
        items: vec![PublicItem::from(ok_buy), PublicItem::from(ok_sell), PublicItem::from(ok_buy2)],
        flow_items: vec![0, 1, 2],
        ..PublicPart::default()
    }
    .to_bytes();

    let make_propose = |node: &NodeCore| {
        let lane = node.committee().lane(0, 0);
        let (batch, avail) =
            BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&flow_pub)).unwrap();
        WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&batch)),
            availability_wire_hex: hex::encode(encode_availability(&avail)),
            valid_polka_hex: None,
            public_hex: Some(flow_pub.to_vec().into()),
        }
    };

    // Conflicted WAL containing `buy_cm` in `FlowOrdersOpened`: committee must refuse.
    let wal_opened = fx.dir.path().join("wal-flow-opened");
    {
        let (mut wal, _) = Wal::open(&wal_opened).unwrap();
        wal.append(&WalRecord::FlowOrdersOpened { orders: vec![buy_cm] }).unwrap();
    }
    let cfg_opened = RoleConfig { wal_dir: wal_opened, ..RoleConfig::load(&fx.made.committee[0]).unwrap() };
    let mut c_opened = NodeCore::open_from(&cfg_opened, &fx.made.manifest, |_| Ok(pre_at_0.clone())).unwrap();
    let err = c_opened.handle(NodeIn::Net { from: PeerId::Sequencer, msg: make_propose(&c_opened) }).unwrap_err();
    assert!(
        err.contains("was in a sum that this member opened"),
        "reopened flow order must be refused: {err}"
    );

    // Positive control: clean WAL accepts the exact same three-order proposal and emits `CastVote`.
    let cfg_clean = RoleConfig {
        wal_dir: fx.dir.path().join("wal-flow-clean"),
        ..RoleConfig::load(&fx.made.committee[0]).unwrap()
    };
    let mut c_clean = NodeCore::open_from(&cfg_clean, &fx.made.manifest, |_| Ok(pre_at_0)).unwrap();
    let out = c_clean.handle(NodeIn::Net { from: PeerId::Sequencer, msg: make_propose(&c_clean) }).unwrap();
    assert!(
        matches!(&out[..], [NodeEffect::Send { to: PeerId::Sequencer, msg: WireMsg::CastVote { .. } }]),
        "clean committee member must emit CastVote for valid three-order flow proposal: {out:?}"
    );
}

fn synthetic_two_gear_l1(manifest: &NetworkManifest, slot: u64, genesis: u64, slot_len: u64) -> L1VaultSnapshot {
    let handoff = manifest.handoff().unwrap();
    let state = manifest.genesis_ledger().unwrap().commitment().to_vec();
    let prods = manifest.producers.as_ref().unwrap();
    let mut stakers = Vec::new();
    for (i, p) in prods.list.iter().enumerate() {
        let key: [u8; 32] = decode_hex_exact("ed25519_pubkey_hex", &p.ed25519_pubkey_hex).unwrap();
        let vrf_bytes: [u8; 32] = decode_hex_exact("vrf_pubkey_hex", &p.vrf_pubkey_hex).unwrap();
        let vrf: [u64; 4] = std::array::from_fn(|k| {
            u64::from_le_bytes(vrf_bytes[8 * k..8 * k + 8].try_into().unwrap())
        });
        stakers.push(Stake { key, vrf, bonded: p.stake, place: i as u32 });
    }
    let table = table_of(&stakers);
    let total: u64 = stakers.iter().map(|s| s.bonded).sum();
    let table_root: [u8; 32] = wide(&table.root())[..32].try_into().unwrap();
    L1VaultSnapshot {
        slot,
        vault_lamports: 50_000_000,
        rent_exempt_minimum: 2_000_000,
        roster: BridgeHandoffWire::from_handoff(&handoff),
        state,
        trail: [0; 32],
        seq: 0,
        settled: vec![],
        deposits_total_count: 0,
        inbox: 0,
        inbox_chain: [0; 32],
        lease_slots: 100,
        log_seq: 0,
        genesis,
        slot_len,
        tip_hex: hex::encode(Tip::GENESIS.to_bytes()),
        density: 0,
        min_bond: BOND,
        staked: total,
        stakers: stakers.clone(),
        tables: vec![EpochTable { epoch: 0, root: table.root(), total, left: total }],
        stood: vec![],
        voters: stakers.iter().map(|s| Voter { key: s.key, weights: vec![(0, s.bonded)] }).collect(),
        certified: None,
        staker: [0; 32],
        table_root,
        bonded: 0,
        unbonding: 0,
        release_slot: 0,
        convicted: false,
        wind_slots: 100,
        window: 0,
        allow_forced_public_tx: false,
        last_settled_slot: genesis,
        last_inbox_progress_slot: genesis,
        last_ref: 0,
        force_slots: 0,
        final_slot: 0,
        final_total: 0,
        vault_epoch: 0,
        frozen: false,
        reclaimed: 0,
        escaped: 0,
        execution: execution_name(manifest).unwrap(),
        dregg_supply: 0,
        finder_dregg: 0,
        pending_deposits: vec![],
    }
}

/// Watchtower must refuse `WireMsg::TwoBlocks` when the two blocks do not constitute a convictable
/// equivocation (identical block repeated, or a rival block with a bad signature), while accepting
/// two distinct blocks genuinely signed by the same producer for the same slot.
#[test]
fn watchtower_refuses_non_convicting_two_blocks_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        two_gear: true,
        producers: vec![30, 25, 20, 15, 10],
        seats: 16,
        max_seqs: 8,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        slot_len: 1,
        lease_slots: 100,
        wind_slots: 100,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let l1 = synthetic_two_gear_l1(&made.manifest, 105, 100, 1);

    // A leader offers a block when two thirds of the stake have reported their view to it, so the
    // committee runs too. Of its messages only the two of the view reach the other side.
    let mut prods: Vec<NodeCore> = (0..made.producers.len())
        .map(|i| {
            let cfg = RoleConfig {
                wal_dir: dir.path().join(format!("p{i}")),
                poll_interval_ms: 50,
                round_timeout_ms: 1_200,
                ..RoleConfig::load(&made.producers[i]).unwrap()
            };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            n.handle(NodeIn::L1Observed(l1.clone())).unwrap();
            n
        })
        .collect();
    let action = MempoolAction::CreateAccount {
        vk: Keys::new([0x59; 32]).vk(),
        commitment: [7, 0, 0, 0],
        number: 0,
        signer_pubkey_hex: None,
    };
    for p in &mut prods {
        p.handle(NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action: action.clone() } })
            .unwrap();
    }
    let mut members: Vec<NodeCore> = made.committee.iter().enumerate()
        .map(|(i, role)| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("m{i}")), ..RoleConfig::load(role).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            n.handle(NodeIn::L1Observed(l1.clone())).unwrap();
            n
        })
        .collect();
    let mut first_block: Option<Block> = None;
    'outer: for tick in 1..=60u64 {
        let at = || NodeIn::Tick { now_ms: tick * 200, l1_slot: 105 + tick };
        let mut wakes = vec![];
        for (i, p) in prods.iter_mut().enumerate() {
            for e in p.handle(at()).unwrap() {
                match e {
                    NodeEffect::Broadcast { msg: WireMsg::ProposeBlock { block_hex, .. }, .. } => {
                        first_block = Some(Block::from_bytes(&hex::decode(&block_hex).unwrap()).unwrap());
                        break 'outer;
                    }
                    NodeEffect::Broadcast { msg: msg @ WireMsg::WakeView { .. }, .. } => wakes.push((PeerId::Producer(i as u32), msg)),
                    _ => {}
                }
            }
        }
        let mut wishes = vec![];
        for (i, m) in members.iter_mut().enumerate() {
            let mut out = vec![];
            for (from, msg) in &wakes {
                out.extend(m.handle(NodeIn::Net { from: from.clone(), msg: msg.clone() }).unwrap());
            }
            out.extend(m.handle(at()).unwrap());
            for e in out {
                if let NodeEffect::Broadcast { msg: msg @ WireMsg::Wish { .. }, .. } | NodeEffect::Send { msg: msg @ WireMsg::Wish { .. }, .. } = e {
                    wishes.push((PeerId::Committee(i as u32), msg));
                }
            }
        }
        for (from, msg) in wishes {
            for n in prods.iter_mut().chain(&mut members) {
                n.handle(NodeIn::Net { from: from.clone(), msg: msg.clone() }).unwrap();
            }
        }
    }
    let block_a = first_block.expect("two-gear producer must emit a signed block");
    let prod_sk = (0..made.producers.len())
        .map(|i| {
            let cfg = RoleConfig::load(&made.producers[i]).unwrap();
            load_ed25519_signing_key(cfg.secret_key_file.unwrap()).unwrap()
        })
        .find(|sk| sk.verifying_key().to_bytes() == block_a.producer)
        .expect("matching producer key");

    let wt_cfg = RoleConfig { wal_dir: dir.path().join("wt"), ..RoleConfig::load(&made.watchtower).unwrap() };
    let mut wt = NodeCore::open(&wt_cfg, &made.manifest).unwrap();
    wt.handle(NodeIn::L1Observed(l1)).unwrap();

    let a_hex = hex::encode(block_a.unproved().to_bytes());
    // 1. Same block twice: not an equivocation -> must be refused.
    let err_dup = wt
        .handle(NodeIn::Net {
            from: PeerId::Producer(0),
            msg: WireMsg::TwoBlocks { blocks_hex: vec![a_hex.clone(), a_hex.clone()] },
        })
        .unwrap_err();
    assert!(
        err_dup.contains("two signatures that are no fault"),
        "identical blocks must fail conviction: {err_dup}"
    );

    // 2. Rival block at same slot with corrupted signature -> must be refused.
    let mut block_b = block_a.unproved();
    block_b.header.ledger[0] ^= 1;
    let instance = made.manifest.vault_address().unwrap();
    let good_sig = prod_sk.sign(&signed_block(&instance, &block_b.header).to_bytes()).to_bytes();
    let mut bad_sig = good_sig;
    bad_sig[0] ^= 0x80;
    block_b.signature = bad_sig;
    let err_sig = wt
        .handle(NodeIn::Net {
            from: PeerId::Producer(0),
            msg: WireMsg::TwoBlocks { blocks_hex: vec![a_hex.clone(), hex::encode(block_b.to_bytes())] },
        })
        .unwrap_err();
    assert!(
        err_sig.contains("two signatures that are no fault"),
        "corrupted rival signature must fail conviction: {err_sig}"
    );

    // 3. Positive control: same rival block with valid signature from `prod_sk` convicts cleanly.
    block_b.signature = good_sig;
    let eff = wt
        .handle(NodeIn::Net {
            from: PeerId::Producer(0),
            msg: WireMsg::TwoBlocks { blocks_hex: vec![a_hex, hex::encode(block_b.to_bytes())] },
        })
        .unwrap();
    assert!(
        eff.iter().any(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { .. }))),
        "genuine equivocation must trigger watchtower alert: {eff:?}"
    );
}
