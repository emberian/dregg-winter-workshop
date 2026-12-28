// SPDX-License-Identifier: AGPL-3.0-or-later
//! One LiteSVM bank through exchange, conviction, handover, forced progress and wind-out.
//! As in the quorum test, the registered batch circuit checks the handover schedule.
//! The pool book and quorum approvals are checked alongside it. Both escape proofs
//! are checked in full on the bank, without installing any receipt as account data.
use super::*;
use crate::anchor::batch_seal;
use crate::config::L1ExecutionKind;
use crate::core::{NodeCore, NodeEffect, NodeIn};
use crate::wire::{PeerId, RpcRequest, WireMsg};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_solana_wire::ledger_run::bytes;
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::{
    fission::{self, Ask, Pool, PoolKey, Rate, Terms},
    flow_curve::{FlowOrderSpec, FlowSide},
    flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap},
    frozen_escape::{self as frozen, EscapeItem, Pins},
    shielded_amm::{Opening, Shielded},
    shielded_note::{Owned, ShieldedKey, WayOut, note_asset, owner_of},
    slot_encrypt::{
        GgmTicketMaster, GgmTicketVerdict, L1_WINDOW_LOG2_DEFAULT, L1WindowEpoch, L1WindowKeys,
        L1WindowSeatTree, Setup, l1_entry_header, l1_window_of_slot, l1_window_slab_ticket,
        open_l1_window_ticket, seal_l1_window_ticket,
    },
    step::{self, Batch, Ledger, short},
};
use std::path::Path;
use std::sync::Arc;

const ESCAPE: Address = [0x5e; 32];
const NOTES: Root = [5, 6, 7, 8];
const TOKEN_ID: u64 = 7;
const NOTE: u64 = 1_500_000;
const LEG: u64 = 512 * 7_000;
const PORT: u64 = NOTE + LEG;
const ANN: Address = [0xb1; 32];
const BOB: Address = [0xb2; 32];

fn tokens(l: &InMemoryLiteSvmL1, at: Pubkey) -> u64 {
    u64_at(&l.account(&at).unwrap().unwrap().data, 64).unwrap()
}

fn convict(l: &InMemoryLiteSvmL1, m: &NetworkManifest, cfg: &RoleConfig, keys: &Path) {
    let key = load_ed25519_signing_key(keys.join("committee-4.ed25519.key")).unwrap();
    let voter = key.verifying_key().to_bytes();
    let finder = load_solana_keypair(cfg.payer_key_file.as_ref().unwrap()).unwrap();
    let watcher = InMemoryLiteSvmL1::new(l.rpc.clone(), m, Some(Arc::new(finder)), None).unwrap();
    let was = watcher.observe_vault().unwrap();
    let msg = |data: &[u8]| {
        let seal = batch_seal(&l.vault_address, was.seq, data).unwrap();
        let msg = WireMsg::anchor_signed(&seal, &[(voter, key.sign(&seal.to_bytes()).to_bytes())]);
        NodeIn::ClientRpc { req_id: 1, req: RpcRequest::PeerMessage { from: PeerId::Producer(1), msg } }
    };
    let actions = |effects: Vec<NodeEffect>| effects.into_iter().filter_map(|e| match e {
        NodeEffect::SubmitL1(a) => Some(a),
        _ => None,
    }).collect::<Vec<_>>();
    let mut tower = NodeCore::open(cfg, m).unwrap();
    assert!(actions(tower.handle(NodeIn::L1Observed(was.clone())).unwrap()).is_empty());
    assert!(actions(tower.handle(msg(b"A")).unwrap()).is_empty());
    let found = actions(tower.handle(msg(b"B")).unwrap());
    assert!(matches!(found.as_slice(), [L1Action::Slash { staker, evidence: Evidence::DoubleSeal(_) }] if *staker == voter));
    drop(tower);
    // Lose every in-flight message. The watchtower must submit from its WAL.
    let mut tower = NodeCore::open(cfg, m).unwrap();
    let replay = actions(tower.handle(NodeIn::L1Observed(was.clone())).unwrap());
    assert!(matches!(replay.as_slice(), [L1Action::Slash { staker, evidence: Evidence::DoubleSeal(_) }] if *staker == voter));
    let head = l.head().unwrap();
    watcher.execute_action(&replay[0]).unwrap();
    let now = watcher.observe_vault().unwrap();
    let bond = 3 * m.min_bond;
    assert_eq!((was.staked, now.staked), (25 * m.min_bond, 22 * m.min_bond));
    assert_eq!(tokens(l, m.bond_account().unwrap().into()), now.staked);
    assert_eq!(now.finder_dregg - was.finder_dregg, bond / 10);
    assert_eq!(was.dregg_supply - now.dregg_supply, bond - bond / 10);
    let p = m.custody.as_ref().unwrap();
    let pool = p.pool(&l.vault_address, &m.dregg_mint().unwrap());
    let at = Pubkey::find_program_address(&[b"SSQSTAKR", pool.as_ref(), &voter], &p.stake.into()).0;
    let record = vault::StakerRecordV3::from_bytes(&l.account(&at).unwrap().unwrap().data).unwrap();
    assert!(record.convicted && record.bonded_amount == 0 && record.unbonding_amount == 0);
    assert!(watcher.execute_action(&found[0]).unwrap_err().contains("taken before"));
    assert_eq!(watcher.observe_vault().unwrap(), now);
    assert_eq!(l.head().unwrap(), head);
    tower.handle(NodeIn::L1Observed(now)).unwrap();
    assert_eq!(tower.anchor_roster().seats[4].stake, 0);
}

struct Frozen {
    notes: Shielded,
    note: Owned,
    sell: KeeperFillCap,
    state: Address,
    opening: Vec<u8>,
}

fn secret(n: u8) -> (Address, Address) {
    ([n; 32], [n ^ 0xff; 32])
}

// A single shielded account in the last batch. Its port covers one note
// and one still-pending seller's money leg, to the last lamport.
fn last_batch(pins: &Pins) -> Frozen {
    let pool = [4; 4];
    let key = ShieldedKey {
        asset: TOKEN_ID, pool: wide(&pool), slack: [4096; 2], floor: 1_000, epoch_slots: 2,
        out: Some(WayOut::by(pins.verifier, pins.tier)),
    };
    let owner = |n| owner_of(&secret(n).0, &secret(n).1);
    let note = Owned {
        note: DrgPool5Note::standard(note_asset(NATIVE), NOTE, owner(1), [1; 24]),
        key: secret(1).0, guard: secret(1).1,
    };
    let mut notes = Shielded::new(key, pins.instance, NOTES, 0)
        .shield(vec![note.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let ladder = FlowLadder { base: 1_000, step: 100, size: 4_096 };
    let spec = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 2, limit_tick: 50 };
    let collateral_per_lot = ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let sell = KeeperFillCap {
        venue_id: bytes(&pool), spec, collateral_per_lot, amount: 2 * collateral_per_lot + 5,
        owner: owner(12), salt: [10; 24],
        to: FlowPayee { money_owner: owner(10), goods_owner: owner(11), salt: [72; 24] },
    };
    let escrow = sell.escrow(&note_asset(NATIVE), &note_asset(TOKEN_ID)).commitment();
    let clear = FlowClear::new(&ladder, 60, 100, GRAINS).unwrap();
    notes.restore_pending(BTreeMap::from([(escrow, clear)]));
    // Use the same account encoding, root and path as the ledger that restores a snapshot.
    let account = step::account(&short(&notes.key.digest()), &notes.commitment());
    let mut genesis = Ledger::genesis(vec![(NOTES, account)], &[]).unwrap();
    genesis.inbox = 4;
    genesis.slot = 3;
    let mut batch = Batch::new(pins.instance, &genesis);
    batch.deposit(NOTES, PORT).unwrap();
    let last = Ledger::from_snapshot_bytes(&batch.ledger().to_snapshot_bytes()).unwrap();
    assert_eq!((last.inbox, last.vault, last.root()), (5, PORT, batch.ledger().root()));
    // Ledger::escape prefixes the account opening with the selector of its recipient.
    let opening = last.escape(&NOTES, 0).unwrap()[1..].to_vec();
    Frozen { notes, note, sell, state: bytes(&last.root()), opening }
}

/// A closed account returns all its lamports. The transaction fee is separate,
/// including when the refund address is also the fee payer.
#[track_caller]
fn refunded(l: &InMemoryLiteSvmL1, at: Pubkey, to: Pubkey, close: impl FnOnce() -> Result<u64, String>) {
    let rent = l.account(&at).unwrap().unwrap().lamports;
    let net = || l.balance(to.as_array()).unwrap() + l.rpc.fees_paid(&to);
    let before = net();
    close().unwrap();
    assert!(l.account(&at).unwrap().is_none(), "account {at} still open");
    assert_eq!(net(), before + rent, "refund of {at} to {to}");
}

fn take(l: &InMemoryLiteSvmL1, f: &Frozen, pins: &Pins, item: EscapeItem, salt: u64) {
    let payer = l.payer().unwrap();
    let run = Pubkey::find_program_address(&[frozen::RUN_SEED, payer.pubkey().as_ref(), &salt.to_le_bytes()], &ESCAPE.into()).0;
    let send = |accounts, data| l.send(&[Instruction { program_id: ESCAPE.into(), accounts, data }], &[payer], HEAVY_UNITS);
    let h = l.head().unwrap();
    assert!(h.frozen && h.state == f.state && h.consumed == 5);
    let begun = f.notes.escape_begun(&item, &l.vault_address, &h.state, h.consumed, pins, &f.opening);
    let pieces = f.notes.escape_items(&item).unwrap();
    let expected = item.statement(&l.vault_address, &h.state);
    let root = item.proof.statements_root;
    let stage = l.check_proof(&l1_shown::SlabCheck { verifier: pins.verifier, proof: item.proof }).unwrap();
    let open = [&[frozen::OPEN][..], &salt.to_le_bytes(), &begun].concat();
    send(vec![signer(payer), rw(run), ro(SYSTEM)], open).unwrap();
    for piece in pieces {
        if piece.len() <= 3_000 {
            send(vec![signer(payer), rw(run)], [&[frozen::ITEMS, 0][..], &piece].concat()).unwrap();
        } else {
            let data = [&[frozen::ITEMS, 1][..], &0u32.to_le_bytes(), &(piece.len() as u32).to_le_bytes()].concat();
            l.with_written(&piece, |at| send(vec![signer(payer), rw(run), ro(at)], data)).unwrap();
        }
    }
    // CERTIFY reads the receipt via OP_FINALIZE_EPHEMERAL_CLOSE, returning
    // the checked stage's rent to its writer in this same transaction.
    refunded(l, stage, payer.pubkey(), || {
        send(vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage)], vec![frozen::CERTIFY])
    });
    let receipt = l.account(&run).unwrap().unwrap();
    assert_eq!(receipt.owner, ESCAPE);
    assert_eq!(receipt.data[..vault::VERIFIED_RECEIPT_V3_MIN_LEN],
        expected.to_verified_receipt(&pins.circuit_id(), stage.as_array(), &root, payer.pubkey().as_array()));
    let before = l.balance(&item.to).unwrap();
    l.escape_frozen(run.to_bytes(), None).unwrap();
    assert!(l.escape_frozen(run.to_bytes(), None).is_err());
    assert_eq!(l.balance(&item.to).unwrap() - before, item.amount);
    assert_eq!(l.head().unwrap().reserve, h.reserve - item.amount);
    refunded(l, run, payer.pubkey(), || send(vec![signer(payer), rw(run), rw(payer.pubkey())], vec![frozen::CLOSE]));
}

fn window_epoch_deal(epoch: u64, n: usize, threshold: u32, seed: [u8; 32], first_slab: u32) -> (L1WindowEpoch, Vec<GgmTicketMaster>, Vec<L1WindowSeatTree>) {
    let setup = Setup::new_single_use(seed, n).unwrap();
    let masters: Vec<_> = (0..n).map(|i| GgmTicketMaster::from_seed(i, epoch, [seed[0].wrapping_add(i as u8); 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 4, first_slab, 1).unwrap()).collect();
    let keys = L1WindowKeys {
        seed, epoch, threshold, tickets_log2: 4, slabs_log2: 1, first_slab,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    (L1WindowEpoch::new(keys).unwrap(), masters, trees)
}

fn envelope(
    l: &InMemoryLiteSvmL1,
    w_epoch: &L1WindowEpoch,
    masters: &mut [GgmTicketMaster],
    trees: &[L1WindowSeatTree],
    msg: &[u8],
    nonce: u8,
) -> (Vec<u8>, Vec<u8>) {
    let vault = &l.vault_address;
    let h = l.head().unwrap();
    let seq = h.total;
    let window = l1_window_of_slot(h.slot, h.seal_window_log2);
    let cols: Vec<_> = (0..trees.len()).map(|i| trees[i].column(w_epoch.setup(), &masters[i], window).unwrap()).collect();
    let seal_ticket = w_epoch.ticket(window, &cols).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let header = l1_entry_header(&[0; 32], 0, &payer, &payer, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let (payload, _) = seal_l1_window_ticket(&seal_ticket, vault, &header, msg, &[nonce; 32]).unwrap();
    l.seal_envelope(0, &payer, &payload, None).unwrap();
    let (_, final_rec) = l.finalized_window_record(seq).unwrap();
    assert_eq!(final_rec.payload, payload);
    assert_eq!(l.finalized_window_record(seq).unwrap().1.payload, payload);
    let (slab_id, ticket_j) = l1_window_slab_ticket(window, w_epoch.keys().tickets_log2).unwrap();
    let mut open_ticket = w_epoch.ticket(window, &cols).unwrap();
    for m in masters.iter_mut().take(w_epoch.keys().threshold as usize) {
        open_ticket.admit_release(&m.release_and_puncture(w_epoch.setup(), slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    let opened = match open_l1_window_ticket(&open_ticket, vault, &header, &final_rec.payload).unwrap() {
        GgmTicketVerdict::Valid { plaintext, .. } => plaintext,
        GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
    };
    assert_eq!(opened, msg);
    (opened, payload)
}

fn open_crossing(l: &InMemoryLiteSvmL1, program: Address, keys: &Path) {
    l.rpc.add_program(&program, &vault_program::crossing_of(None).unwrap().expect("emit solift/crossing")).unwrap();
    let authority = load_solana_keypair(keys.join("authority.key")).unwrap();
    let ticket = Pubkey::find_program_address(&[crossing::TICKET_SEED, &l.vault_address], &program.into()).0;
    let accounts = vec![signer(&authority), ro(l.vault()), rw(ticket), ro(SYSTEM), ro(TOKEN)];
    let ix = Instruction { program_id: program.into(), accounts, data: vec![crossing::OPEN] };
    l.send(&[ix], &[&authority], HEAVY_UNITS).unwrap();
    let a = l.account(&ticket).unwrap().unwrap();
    assert_eq!((a.owner, u64_at(&a.data, 36).unwrap()), (TOKEN.to_bytes(), 0));
}

#[test]
#[ignore = "heavy custody lifecycle, run by ssq-matrix with the emitted SBF programs"]
fn exchange_conviction_handover_halt_and_wind_out() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x37; 32]), pool: false, custody: true, producers: vec![7, 6, 5, 4, 3], seats: 25,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1, max_seqs: 2, ticket_bits: 0, tickets: 0, relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut manifest = made.manifest;
    let keys = &made.keys_dir;
    let inst = manifest.step_chain().unwrap().instance();
    let pins = Pins { instance: inst, verifier: [98; 32], tier: 1 };
    let quorum = manifest.step_quorum().unwrap().unwrap();
    assert_eq!((quorum.members.iter().map(|x| x.1).sum::<u64>(), quorum.threshold), (25, 17));
    let files: Vec<_> = made.committee.iter().map(|c| RoleConfig::load(c).unwrap().step_key_file.unwrap()).collect();
    let seats = || files.iter().take(4).map(|f| SeatKeys::open(f, &inst).unwrap()).collect::<Vec<_>>();
    let next = Quorum::by_stake(seats().iter_mut().map(|s| s.vk(1)).collect(), &[7, 6, 5, 4]).unwrap();
    let clock0: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
    let first_slab = (l1_window_of_slot(clock0.slot, L1_WINDOW_LOG2_DEFAULT) >> 4) as u32;
    let (w_epoch, mut old_masters, old_trees) = window_epoch_deal(0, 5, 4, [0xa1; 32], first_slab);
    let (new_epoch, mut new_masters, new_trees) = window_epoch_deal(1, 4, 3, [0xa2; 32], first_slab);
    let rotation = Rotation { committee: next.root(), epoch_key_hash: new_epoch.key_hash() };
    assert_eq!(rotation.commitment(), HostKeccak256.keccak256_slices(&[b"SSQROT01", &next.root(), &new_epoch.key_hash()]));
    let mut circuit = handover_circuit(rotation.commitment());
    // Shift the schedule to inbox cursors 3,4,5. Only the middle batch rotates.
    let [a, b, c] = [3, 4, 5].map(|i| Ext3([i, 0, 0]));
    circuit.0[2][4 * (2 * 30 + 1) + 1] = a + c;
    circuit.0[2][1] = (a + b) * (b + c);
    circuit.0[3][1] = a * c;
    manifest.lease_slots = 5;
    manifest.wind_slots = 120;
    let cross = [0x6f; 32];
    let p = manifest.custody.as_mut().unwrap();
    p.force_window = 20;
    p.crossing = Some(cross);
    p.batch_circuit = circuit.key_id(|b| Sha256::digest(b).into());
    p.escape_verifier = Some(ESCAPE);
    p.escape_circuit = pins.circuit_id();
    p.epoch_key_hash = w_epoch.key_hash();
    p.seal_window_log2 = L1_WINDOW_LOG2_DEFAULT;
    manifest.forced_windows = None;
    let m = &manifest;
    let vault = m.vault_address().unwrap();
    let mint = m.dregg_mint().unwrap();
    let verifier = vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let boot = || bootstrap_l1_with_verifier(m, vault_program::LEAN, keys, Some(&verifier)).unwrap();
    let l = boot();
    let initialized = l.head().unwrap();
    // This lifecycle sends timed clock-window ticket payloads and refunds full record rent.
    assert_eq!((initialized.forced_fee, initialized.seal_window_log2), (0, L1_WINDOW_LOG2_DEFAULT));
    assert_eq!((initialized.lag, initialized.force, initialized.wind), (5, 20, 120));
    let rent = l.balance(&vault).unwrap();
    let trader = |bank: &InMemoryLiteSvmL1| {
        let owner = load_solana_keypair(keys.join("producer-1.key")).unwrap();
        InMemoryLiteSvmL1::new(bank.rpc.clone(), m, Some(Arc::new(owner)), None).unwrap()
    };
    let user = trader(&l);
    let who = user.payer().unwrap().pubkey().to_bytes();
    let source = associated_token_address(&who, &mint);
    let reserve = l.token(&mint).unwrap().reserve;
    let stock = tokens(&l, source.into());
    let check = |sol, spl| {
        assert_eq!(l.head().unwrap().reserve, sol);
        assert_eq!(l.balance(&vault).unwrap(), rent + sol);
        assert_eq!(tokens(&l, reserve), spl);
    };
    open_crossing(&l, cross, keys);
    l.rpc.add_program(&pins.verifier, &std::fs::read(std::env::var_os("DSIG_SOLANA_SBF_SO").unwrap()).unwrap()).unwrap();
    for a in [ANN, BOB] {
        l.airdrop(&a, 2_000_000).unwrap();
    }
    let fund = |u: &InMemoryLiteSvmL1| {
        u.enqueue(Kind::Deposit, who, 22_000_000, None, &[], None).unwrap();
        u.enqueue(Kind::Deposit, who, 22_000, None, &[], Some((mint, source))).unwrap();
    };
    // Reconcile the three owners from actual bank balances, including any
    // fees on refusals. The trader also funds the permanent SPL reserve
    // account on the first token deposit. Count its lamports, not its tokens.
    assert!(l.account(&reserve).unwrap().is_none());
    let accounted = || [who, ANN, BOB, reserve.to_bytes()].map(|a| {
        u128::from(l.balance(&a).unwrap()) + u128::from(l.rpc.fees_paid(&a.into()))
    }).into_iter().sum::<u128>();
    let initial = accounted();
    fund(&user);
    let reserve_rent = l.rpc.rent_exempt_minimum(165).unwrap();
    assert_eq!(l.balance(reserve.as_array()).unwrap(), reserve_rent);
    let lent = |i| u128::from(l.account(&l.record(INBOX, i)).unwrap().unwrap().lamports);
    assert_eq!(accounted() + 22_000_000 + lent(0) + lent(1), initial);
    assert_eq!(tokens(&l, source.into()) + 22_000, stock);
    check(22_000_000, 22_000);
    // A confirmed branch disappears before its third record finalizes.
    let fork = boot();
    fund(&trader(&fork));
    assert_eq!(fork.head().unwrap().tip, l.head().unwrap().tip);
    let fork_w = l1_window_of_slot(fork.head().unwrap().slot, L1_WINDOW_LOG2_DEFAULT);
    let fork_cols: Vec<_> = (0..old_trees.len()).map(|i| old_trees[i].column(w_epoch.setup(), &old_masters[i], fork_w).unwrap()).collect();
    let fork_ticket = w_epoch.ticket(fork_w, &fork_cols).unwrap();
    let fork_payer = fork.payer().unwrap().pubkey().to_bytes();
    let fork_hdr = l1_entry_header(&[0; 32], 0, &fork_payer, &fork_payer, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let (lost_payload, _) = seal_l1_window_ticket(&fork_ticket, &vault, &fork_hdr, b"obsolete", &[0x27; 32]).unwrap();
    fork.seal_envelope(0, &fork_payer, &lost_payload, None).unwrap();
    assert_eq!(fork.inbox_record(2).unwrap().payload, lost_payload);
    assert!(l.finalized_window_record(2).is_err());
    let orders = [2_000_000u64, 2_000].map(u64::to_le_bytes).concat();
    let (opened, expected_payload) = envelope(&l, &w_epoch, &mut old_masters, &old_trees, &orders, 0x28);
    assert_ne!(l.head().unwrap().tip, fork.head().unwrap().tip);
    drop(fork);
    let pool = Pool { lamports: 20_000_000, tokens: 20_000, fees: 0, withheld: 0 };
    let terms = Terms { fee: Rate { parts: 30, cap: 10_000 }, transfer: Rate { parts: 0, cap: 0 } };
    let asks = [false, true].map(|sell| Ask { sell, amount: u64_at(&opened, 8 * sell as usize).unwrap(), least: 1 });
    let (out, _) = fission::run(&PoolKey { terms, asset: TOKEN_ID }, &pool, &asks).unwrap();
    // Buy with 1,994,000 after the 6,000 fee. Selling 2,000 into the
    // resulting reserves pays 2,179,026 less 6,538 (30 bps, rounded up).
    assert_eq!(out.paid, [1_813, 2_172_488]);
    assert_eq!(out.after, Pool { lamports: 19_814_974, tokens: 20_187, fees: 12_538, withheld: 0 });
    let [sol, spl] = out.after.holds();
    assert_eq!((sol + out.paid[1], spl + out.paid[0]), (22_000_000, 22_000));

    let settle = |to: u64, post: Address, exits: &[ExitLeaf], change: Option<Rotation>| {
        let before = l.head().unwrap();
        let frame = if to == 5 {
            assert!(before.can_self_propose());
            let frame = l.settlement_frame(post, exits, to, None).unwrap();
            assert_eq!(frame.statement.proved_committee_root, [0; 32]);
            frame
        } else {
            assert_eq!(before.committee, quorum.root());
            let frame = l.frame_to_sign(&before, post, exits, to, change).unwrap();
            let nonce = nonce_of(&m.vault_shares(), before.batch, 0).unwrap();
            // Publish the actual prefix, including the envelope and both successor names.
            let deposits = (before.consumed..to).map(|i| {
                let entry = l.inbox_record(i).unwrap().wire().to_entry().unwrap();
                entry.to_bytes().into()
            }).collect();
            let public = PublicPart {
                slot: before.batch + 1, inbox: before.consumed, deposits, prices: [1, 1, 1_000],
                rotation: change, ..PublicPart::default()
            };
            let seal = batch_seal(&vault, before.batch, &public.to_bytes()).unwrap();
            let word = settlement_word(&frame.statement, &seal.zoda_da_root, nonce, &inst);
            let votes = seats().iter_mut().enumerate().map(|(i, seat)| (i as u32, seat.sign(nonce, &word).unwrap())).collect();
            quorum.approval(&votes, nonce).unwrap().check(&before.committee, &word).unwrap();
            frame
        };
        let mut witness = [Ext3::ZERO; 32];
        if change.is_some() {
            witness[0] = Ext3::ONE;
        }
        let proof = l.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let receipt = l.verify_external(&proof, vault::VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        let mut pending_rents = Vec::new();
        for i in before.consumed..to {
            let pda = l.record(INBOX, i);
            let refund = l.inbox_record(i).unwrap().refund;
            let rent = l.account(&pda).unwrap().unwrap().lamports;
            let before_net = l.balance(&refund).unwrap() + l.rpc.fees_paid(&refund.into());
            pending_rents.push((i, pda, refund, rent, before_net));
        }
        if to == 5 {
            assert!(user.execute_action(&L1Action::SettlePending).unwrap() > 0);
        } else {
            l.settle_receipt(receipt, &frame).unwrap();
        }
        let settled = l.head().unwrap();
        assert!(l.settle_receipt(receipt, &frame).is_err());
        assert_eq!(l.head().unwrap(), settled);
        // `settle_receipt` / `SettlePending` atomically closed every consumed inbox record in the SETTLE tx.
        // Verify atomic rent refunds BEFORE closing `receipt` (whose rent also refunds to `l.payer()`),
        // accounting for any `Outbox` PDA rent funded by the settler in the same `OP_SETTLE` instruction.
        let outbox_rent = l.account(&l.record(vault::OUTBOX_V3_SEED, before.batch)).unwrap().map_or(0, |a| a.lamports);
        let settler = if to == 5 { user.payer().unwrap().pubkey().to_bytes() } else { l.payer().unwrap().pubkey().to_bytes() };
        let mut expected_refund: BTreeMap<Address, (u64, u64)> = BTreeMap::new();
        for (_, pda, refund, rent, before_net) in pending_rents {
            assert!(l.account(&pda).unwrap().is_none(), "consumed inbox {pda} must close atomically with SETTLE");
            expected_refund.entry(refund).and_modify(|e| e.1 += rent).or_insert((before_net, rent));
        }
        for (refund, (before_net, total_rent)) in expected_refund {
            let after_net = l.balance(&refund).unwrap() + l.rpc.fees_paid(&refund.into());
            let spent_on_outbox = if refund == settler { outbox_rent } else { 0 };
            assert_eq!(after_net + spent_on_outbox, before_net + total_rent, "atomic rent refund to {refund:?}");
        }
        refunded(&l, receipt.into(), l.payer().unwrap().pubkey(), || l.close_receipt(receipt));
        let after = l.head().unwrap();
        assert_eq!((after.batch, after.consumed, after.state), (before.batch + 1, to, post));
        assert_eq!(after.last_inbox_progress_slot, after.last_settle);
        after
    };
    let payment = ExitLeaf { amount: out.paid[1], recipient: who, decimals: 0, mint: [0; 32], call_hash: [0; 32] };
    let goods = ExitLeaf { amount: out.paid[0], mint, decimals: u64::from(l.token(&mint).unwrap().decimals), ..payment };
    let exits = [payment, goods];
    // Independent restart control (exact replay-control.diff). Same deterministic test epoch.
    assert_eq!(l.finalized_window_record(2).unwrap().1.payload, expected_payload);
    let after = settle(3, bytes(&out.after.commitment()), &exits, None);
    assert_eq!((after.epoch, after.epoch_key_hash), (0, w_epoch.key_hash()));
    assert!(l.account(&l.record(INBOX, 2)).unwrap().is_none());
    eprintln!("REPLAY epoch=0 seq=2 present before close, absent after, trying fresh seat");
    assert_eq!(l.finalized_window_record(2).expect("replay across close_consumed").1.payload, expected_payload);
    // Cold-restart VaultClient (brand new client, empty RAM, sharing only L1 RPC) also replays across close_consumed!
    let cold = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap();
    assert_eq!(cold.finalized_window_record(2).expect("cold restart replay across close_consumed").1.payload, expected_payload);
    let had = l.balance(&who).unwrap();
    l.claim_exit(0, &exits, 0, None).unwrap();
    l.claim_exit(0, &exits, 1, Some(source)).unwrap();
    assert_eq!(l.balance(&who).unwrap() - had, payment.amount);
    assert_eq!(tokens(&l, source.into()), stock - spl);
    assert_eq!(accounted() + u128::from(sol), initial);
    assert!(l.outbox(0).unwrap().is_none());
    check(sol, spl);
    convict(&l, m, &RoleConfig::load(&made.watchtower).unwrap(), keys);
    check(sol, spl);

    // The remaining signers name both successors. Withdraw the rest of the
    // traded SPL mint and send all but the private port via the trampoline.
    l.enqueue(Kind::Deposit, who, 0, None, &rotation.commitment(), None).unwrap();
    let from = [0x33; 32];
    let tramp = m.trampoline_program_id().unwrap().unwrap();
    let caller = Pubkey::find_program_address(&[vault::CALLER_SEED, &vault, &from], &tramp.into()).0;
    l.airdrop(caller.as_array(), 2_000_000).unwrap();
    let amount = sol.checked_sub(PORT).unwrap();
    let call = [&[0u8; 32][..], &[0, 2], caller.as_ref(), &[1], &who, &[1], &2u32.to_le_bytes(), &amount.to_le_bytes()].concat();
    let exits = [
        ExitLeaf { amount: spl, ..goods },
        ExitLeaf { recipient: caller.to_bytes(), call_hash: bytes(&vault::call_digest(&from, &call)), amount, ..payment },
    ];
    let handed = settle(4, rotation.commitment(), &exits, Some(rotation));
    assert_eq!((handed.epoch, handed.committee, handed.epoch_key_hash), (1, next.root(), new_epoch.key_hash()));
    let had = l.balance(&who).unwrap();
    l.claim_exit(1, &exits, 0, Some(source)).unwrap();
    l.invoke_exit(1, &exits, 1, &from, &call, [0; 32], vec![rw(caller), rw(who.into())]).unwrap();
    assert_eq!(l.balance(&who).unwrap() - had, amount);
    assert_eq!(l.balance(caller.as_array()).unwrap(), 2_000_000);
    assert_eq!(tokens(&l, source.into()), stock);
    assert!(l.unclaimed(1, 2).unwrap().is_empty());
    assert!(l.outbox(1).unwrap().is_none());
    assert_eq!(accounted() + u128::from(PORT), initial);
    check(PORT, 0);

    let f = last_batch(&pins);
    envelope(&l, &new_epoch, &mut new_masters, &new_trees, &f.state, 0x29);
    l.warp_slots(handed.force).unwrap();
    assert!(!l.head().unwrap().can_self_propose());
    assert_eq!(user.execute_action(&L1Action::SettlePending).unwrap(), 0);
    l.warp_slots(1).unwrap();
    let forced = settle(5, f.state, &[], None);
    assert_eq!((forced.epoch, forced.committee, forced.epoch_key_hash), (1, next.root(), new_epoch.key_hash()));
    assert!(!forced.can_self_propose());
    check(PORT, 0);

    user.enqueue(Kind::Deposit, who, 4_000_000, Some(who), &[], None).unwrap();
    user.enqueue(Kind::Deposit, who, 500, Some(who), &[], Some((mint, source))).unwrap();
    check(PORT + 4_000_000, 500);
    assert_eq!(tokens(&l, source.into()) + 500, stock);
    assert_eq!(accounted() + u128::from(PORT) + 4_000_000 + lent(5) + lent(6), initial);
    let rents = [5, 6].map(|seq| l.account(&l.record(INBOX, seq)).unwrap().unwrap().lamports);
    l.warp_slots(forced.wind).unwrap();
    assert!(l.reclaim(5, None).is_err());
    l.warp_slots(1).unwrap();
    assert!(!l.head().unwrap().frozen);
    let had = l.balance(&who).unwrap();
    l.reclaim(5, None).unwrap();
    assert_eq!(l.balance(&who).unwrap() - had, 4_000_000 + rents[0]);
    let frozen = l.head().unwrap();
    assert!(frozen.frozen && !frozen.can_self_propose());
    assert!(l.reclaim(5, None).is_err());
    assert!(l.reclaim(4, None).is_err());
    check(PORT, 500);
    l.reclaim(6, Some(source)).unwrap();
    assert!(l.reclaim(6, Some(source)).is_err());
    assert_eq!(l.balance(&who).unwrap() - had, 4_000_000 + rents[0] + rents[1]);
    assert_eq!(tokens(&l, source.into()), stock);
    check(PORT, 0);
    let note = f.notes.escape_note(&f.note, &ANN, pins.tier, [7; 32]).unwrap();
    assert_eq!(note.amount, NOTE);
    take(&l, &f, &pins, note, 1);
    check(LEG, 0);
    let (key, guard) = secret(10);
    let leg = f.notes.escape_leg(&f.sell, (&key, &guard), &BOB, pins.tier, [8; 32]).unwrap();
    assert_eq!(leg.amount, LEG);
    take(&l, &f, &pins, leg, 2);
    assert_eq!((l.balance(&ANN).unwrap(), l.balance(&BOB).unwrap()), (2_000_000 + NOTE, 2_000_000 + LEG));
    check(0, 0);
    assert_eq!(accounted(), initial);
    assert_eq!(l.balance(reserve.as_array()).unwrap(), reserve_rent);
    assert_eq!(tokens(&l, source.into()), stock);
    // Count completed instructions on every emitted program, including the two
    // owner proofs and the single conviction recovered from the watchtower WAL.
    let count = |program: &Address, op| l.rpc.spent(program).iter().flat_map(|t| &t.ops).filter(|(code, _)| *code == op).count();
    assert_eq!(count(&cross, crossing::OPEN), 1);
    assert_eq!(count(&tramp, vault::TRAMPOLINE_OP), 1);
    assert_eq!(count(&m.custody.as_ref().unwrap().stake, vault::OP_STAKE_SLASH_EQUIVOCATION), 1);
    assert_eq!(count(&ESCAPE, frozen::CERTIFY), 2);
    assert_eq!(count(&ESCAPE, frozen::CLOSE), 2);
    let spent = l.rpc.spent(&l.program_id);
    let calls = |op| spent.iter().flat_map(|t| &t.ops).filter(|(code, _)| *code == op).count();
    assert_eq!(calls(vault::OP_SETTLE), 3);
    assert_eq!(calls(vault::OP_RECLAIM_UNCONSUMED_INBOX), 2);
    assert_eq!(calls(vault::OP_ESCAPE_FROZEN), 2);
    let units = spent.iter().map(|t| t.units).sum::<u64>();
    let fees = spent.iter().map(|t| t.fee).sum::<u64>();
    println!("{} successful bank transactions, {units} CU, {fees} lamports in fees, vault rent {rent}, SPL account rent {reserve_rent}, zero reserves", spent.len());
}
