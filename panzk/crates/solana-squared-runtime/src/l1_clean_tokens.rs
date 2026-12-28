// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tokens in the queue of a vault that settles by proofs, from the deposit to the claim, on the emitted program and the token programs. The mints here are not registered: whoever sends one
//! has it back in the batch that comes to the entry, and the entries behind it are taken in.
//! What the verifier leaves is laid here, so the statement is the batch's and no proof is made.

use super::*;
use crate::book::{Assembled, DeskState, Env, PublicPart, assemble, flows_of};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::explorer::items::{Item, steps};
use crate::vault_program;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::Crossing;

const WHO: Address = [0xA1; 32];
/// Another address that differs only in its last byte.
const NEIGHBOUR: Address = {
    let mut a = WHO;
    a[31] = 0xB2;
    a
};

pub(super) fn holding(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = [&mint[..], owner, &amount.to_le_bytes(), &[0; 93]].concat();
    d[108] = 1;
    d
}

/// The batch after `pre` that takes in all that waits.
fn next(env: &mut Env, l: &InMemoryLiteSvmL1, pre: &DeskState, slot: u64, bend: impl Fn(&mut crate::book::Entry)) -> Assembled {
    let s = l.observe_vault().unwrap();
    let mut entries: Vec<_> = s.pending_deposits.iter().map(|d| d.to_entry().unwrap()).collect();
    entries.iter_mut().for_each(bend);
    let public = PublicPart { slot, inbox: s.inbox, deposits: entries.iter().map(|e| e.to_bytes().into()).collect(), prices: [1, 1, 1_000], ..PublicPart::default() };
    assemble(env, pre, &public, &[], false).unwrap()
}

/// The vault takes a fee for a forced entry and asks a sealed one for its window, and the client that closes a record has the fee.
#[test]
fn the_manifest_names_the_fee_and_the_window_and_the_fee_is_the_closers() {
    const FEE: u64 = 700_000;
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let p = m.custody.as_mut().unwrap();
    assert_eq!((p.forced_fee, p.seal_window_log2), (0, 0));
    assert!(!toml::to_string(&p).unwrap().contains("forced_fee"), "a manifest that names neither is the same as before");
    (p.batch_circuit, p.escape_circuit, p.forced_fee, p.seal_window_log2) = ([1; 32], [2; 32], vault::MAX_FORCED_FEE_V3 + 1, 6);
    let open = |m: &NetworkManifest| bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN));
    assert!(open(m).err().unwrap().contains("2^32"));
    let p = m.custody.as_mut().unwrap();
    p.forced_fee = FEE;
    p.seal_window_log2 = 9;
    assert!(open(m).err().unwrap().contains("2^8"));
    let p = m.custody.as_mut().unwrap();
    p.seal_window_log2 = 8;
    let p = p.clone();
    let l = open(m).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let h = l.head().unwrap();
    assert_eq!((h.forced_fee, h.seal_window_log2), (FEE, 8));
    // At slot 447 a 64-slot window would have ended. A 256-slot one is still open.
    assert!(Head { slot: 447, ..h }.closed_ticket_window(271).is_err());
    assert_eq!(Head { slot: 512, ..h }.closed_ticket_window(271).unwrap(), 1);
    assert_eq!(Head { slot: 447, seal_window_log2: 0, ..h }.closed_ticket_window(271).unwrap(), 4);
    let mut mismatched = m.clone();
    mismatched.custody.as_mut().unwrap().forced_fee += 1;
    let other = InMemoryLiteSvmL1::new(l.rpc.clone(), &mismatched, None, None).unwrap();
    assert!(other.head().unwrap_err().contains("manifest"));

    let back = [0xB4; 32];
    l.rpc.put(&back, &[0; 32], vec![]).unwrap();
    let names = |window: u64| [&window.to_le_bytes()[..], &h.epoch.to_le_bytes(), b"sealed"].concat();
    let send = |kind, payload: &[u8]| l.enqueue(kind, WHO, 0, Some(back), payload, None);
    assert!(send(Kind::EpochEnvelope, &names((h.slot >> 8) + 1)).is_err());
    send(Kind::EpochEnvelope, &names(h.slot >> 8)).unwrap();
    send(Kind::Deposit, &[]).unwrap();
    let rent = |seq: u64, len| (l.account(&l.record(INBOX, seq)).unwrap().unwrap().lamports, l.rpc.rent_exempt_minimum(vault::INBOX_V3_HEADER_LEN + len).unwrap());
    let ((forced, cost), (deposit, plain)) = (rent(0, 22), rent(1, 0));
    assert_eq!((forced, deposit), (cost + FEE, plain));

    let frame = l.settlement_frame([0x71; 32], &[], 2, None).unwrap();
    let receipt = [0x81; 32];
    l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    let of = |k: &Address| l.balance(k).unwrap();
    let outbox_rent = l.rpc.rent_exempt_minimum(vault::OUTBOX_V3_LEN).unwrap();
    // Atomic `settle_receipt`: settles batch 0 AND closes both consumed inbox records in ONE transaction,
    // paying `FEE` directly to the settler (`payer`) and refunding both rents to `back`!
    let had = (of(&payer), of(&back));
    let before_txs = l.rpc.spent(&l.program_id).len();
    l.settle_receipt(receipt, &frame).unwrap();
    let after_spent = l.rpc.spent(&l.program_id);
    assert_eq!(after_spent.len(), before_txs + 1, "SETTLE + 2 close_consumed must land in ONE atomic transaction");
    assert_eq!(
        after_spent.last().unwrap().ops.iter().map(|(op, _)| *op).collect::<Vec<_>>(),
        vec![vault::OP_SETTLE, vault::OP_CLOSE_CONSUMED_INBOX, vault::OP_CLOSE_CONSUMED_INBOX]
    );
    assert!(l.account(&l.record(INBOX, 0)).unwrap().is_none());
    assert!(l.account(&l.record(INBOX, 1)).unwrap().is_none());
    // Outbox is not created for 0 exits, so payer's exact delta is +FEE - 5_000 (single tx signature fee).
    let _ = outbox_rent;
    assert_eq!((of(&payer) + 5_000 - had.0, of(&back) - had.1), (FEE, cost + plain));

    // Also verify standalone `close_consumed` when settlement is submitted without bundled closes (`settle_receipt_only`).
    let h2 = l.head().unwrap();
    send(Kind::EpochEnvelope, &names(h2.slot >> 8)).unwrap();
    let (forced2, cost2) = rent(2, 22);
    assert_eq!(forced2, cost2 + FEE);
    let frame2 = l.settlement_frame([0x72; 32], &[], 3, None).unwrap();
    let receipt2 = [0x82; 32];
    l.rpc.put(&receipt2, &p.decider, frame2.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt_only(receipt2, &frame2).unwrap();
    assert!(l.account(&l.record(INBOX, 2)).unwrap().is_some());
    let had = (of(&payer), of(&back));
    l.close_consumed(2).unwrap();
    assert_eq!((of(&payer) + 5_000 - had.0, of(&back) - had.1), (FEE, cost2));
}

/// End-to-end replay control + timed (`K = 8`, not 6!) `seal_l1_window_ticket` client sender +
/// atomic `SETTLE + close_consumed` `V3_FORCED_FEE` + cold restart (both untimed and timed, plus third-party close).
#[test]
fn replay_control_cold_restart_untimed_and_timed_across_atomic_settle_and_third_party_close() {
    use crate::book::again;
    use crate::anchor::{AnchorVote, Sealers, batch_seal};
    use crate::book::Entry;
    use crate::config::load_ed25519_signing_key;
    use crate::handover::custody::{EpochKeys, Local};
    use crate::quorum_seat::Quorum;
    use crate::tickets::{Opening as GivenKeys, SlabJob, Tickets};
    use crate::wire::MempoolAction;
    use ed25519_dalek::{Signer as _, SigningKey};
    use panzk_zkvm::solana_squared::{
        blind_seq::Weights,
        flow_curve::FlowKeyDeal,
        flow_share_proof::FlowShareKeys,
        round_layer::{RoundBook, RoundKeys, RoundSeeds, RoundSetup},
        slot_encrypt::{
            GgmTicketMaster, GgmTicketVerdict, L1_WINDOW_LOG2_DEFAULT, L1WindowEpoch, L1WindowKeys,
            L1WindowSeatTree, Setup, l1_entry_header, l1_window_key_hash, l1_window_of_slot,
            l1_window_slab_ticket, open_l1_window_ticket,
        },
        step::{claims::vk_of, home_of},
        evidence::VkDesc,
    };

    // === Part 1: Timed (K = 6, forced_fee = 700_000) — atomic SETTLE+close_consumed, replay-control, cold restart, tampered archive rejection, third-party close ===
    {
        const FEE: u64 = 700_000;
        const K6: u8 = L1_WINDOW_LOG2_DEFAULT;
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            forced_fee: FEE,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net6"))
        })
        .unwrap();
        let seed = [0xa1u8; 32];
        let setup = Setup::new_single_use(seed, 4).unwrap();
        let clock0: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
        let first_slab = (l1_window_of_slot(clock0.slot, K6) >> 4) as u32;
        let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 0, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 4, first_slab, 1).unwrap()).collect();
        let wkeys = L1WindowKeys {
            seed, epoch: 0, threshold: 3, tickets_log2: 4, slabs_log2: 1, first_slab,
            roots: trees.iter().map(L1WindowSeatTree::root).collect(),
        };
        let w_epoch = L1WindowEpoch::new(wkeys.clone()).unwrap();
        {
            let p = made.manifest.custody.as_mut().unwrap();
            (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([1; 32], [2; 32], w_epoch.key_hash());
            p.seal_window_log2 = K6;
            made.manifest.forced_windows = None;
        }
        let m = &made.manifest;
        let p = m.custody.clone().unwrap();
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let back = [0xC1; 32];
        l.rpc.put(&back, &[0; 32], vec![]).unwrap();

        // Build self-verifying EpochKeyDescriptor::Windowed and verify against finalized VaultV3.epoch_enc_key_hash.
        assert!(EpochKeyDescriptor::from_window_keys(l.vault_address, 0, &wkeys).is_err());
        let desc = EpochKeyDescriptor::from_window_keys(l.vault_address, K6, &wkeys).unwrap();
        l.verify_and_record_epoch_descriptor(&desc).unwrap();

        l.enqueue(Kind::Deposit, WHO, 1_000_000, Some(back), &[], None).unwrap();
        let w0 = l1_window_of_slot(l.head().unwrap().slot, K6);
        let cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], w0).unwrap()).collect();
        let (seq1, used_w0, env0_payload) = l
            .seal_window_ticket_with_descriptor(&desc, &cols, back, 0, Some(back), b"forced-order-0", &[0x28; 32], None)
            .unwrap();
        assert_eq!((seq1, used_w0), (1, w0));
        let rec0 = ConsumedInboxRecord::from_record(&l.inbox_record(0).unwrap());
        let rec1 = ConsumedInboxRecord::from_record(&l.inbox_record(1).unwrap());
        let (_, expected) = l.finalized_window_record(1).unwrap();
        assert_eq!(expected.payload, env0_payload);
        // Verify opening works cleanly before settle with 3-of-4 window keys.
        let (slab_id, ticket_j) = l1_window_slab_ticket(w0, 4).unwrap();
        let mut open_ticket = w_epoch.ticket(w0, &cols).unwrap();
        for m in &mut masters[..3] {
            open_ticket.admit_release(&m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).unwrap();
        }
        let header1 = l1_entry_header(&[0; 32], 0, &back, &back, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
        let opened0 = match open_l1_window_ticket(&open_ticket, &l.vault_address, &header1, &env0_payload).unwrap() {
            GgmTicketVerdict::Valid { plaintext, .. } => plaintext,
            GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
        };
        assert_eq!(opened0, b"forced-order-0");

        // Commit descriptor + consumed inbox records into PublicPart -> DeskState (After checkpoint) & roundtrip bytes!
        let mut book_env = Env::new(m, None, &made.keys_dir).unwrap();
        let genesis = DeskState::genesis(&book_env, m).unwrap();
        book_env.record_window(1, &l.inbox_record(1).unwrap().wire().to_entry().unwrap(), Some(opened0)).unwrap();
        let deposits: Vec<crate::wire::HexBytes> = (0..2).map(|i| l.inbox_record(i).unwrap().wire().to_entry().unwrap().to_bytes().into()).collect();
        let public = PublicPart {
            slot: 1,
            inbox: 0,
            deposits,
            prices: [1, 1, 1_000],
            epoch_key_descriptor: Some(desc.clone()),
            // Entry zero is a deposit. Only the sealed entry contributes a posting slot.
            sealed_slots: vec![rec1.posted_slot],
            consumed_inbox: vec![rec0.clone(), rec1.clone()],
            ..PublicPart::default()
        };
        let assembled = assemble(&mut book_env, &genesis, &public, &[], false).unwrap();
        let restored_state = DeskState::from_bytes(&book_env, &assembled.after.to_bytes()).unwrap();
        assert_eq!(restored_state.epoch_keys.get(&0), Some(&desc));
        assert_eq!(restored_state.consumed_inbox.get(&1), Some(&rec1));

        // Atomic SETTLE + close_consumed closes BOTH records and pays V3_FORCED_FEE to settler in ONE tx!
        let payer_before = l.balance(&payer).unwrap();
        let back_before = l.balance(&back).unwrap();
        let rent0 = l.account(&l.record(INBOX, 0)).unwrap().unwrap().lamports;
        let rent1_total = l.account(&l.record(INBOX, 1)).unwrap().unwrap().lamports;
        let frame = l.settlement_frame([0x91; 32], &[], 2, None).unwrap();
        let receipt = [0x92; 32];
        l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt(receipt, &frame).unwrap();
        assert!(l.account(&l.record(INBOX, 0)).unwrap().is_none());
        assert!(l.account(&l.record(INBOX, 1)).unwrap().is_none());
        assert_eq!(l.balance(&payer).unwrap() + 5_000 - payer_before, FEE);
        assert_eq!(l.balance(&back).unwrap() - back_before, rent0 + (rent1_total - FEE));

        // (a) Same-process fresh seat replay across close_consumed (replay-control.diff)!
        assert_eq!(l.finalized_window_record(1).unwrap().1.payload, env0_payload);

        // (b) Cold restart with persisted disk FinalizedInboxArchive seeded from DeskState (After checkpoint)!
        let archive_path = dir.path().join("archive.json");
        let writer_arch = FinalizedInboxArchive::open(&archive_path).unwrap();
        writer_arch.seed_from_desk_state(&restored_state).unwrap();
        let cold_arch = Arc::new(FinalizedInboxArchive::open(&archive_path).unwrap());
        let cold_disk = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap().with_inbox_archive(cold_arch);
        assert_eq!(cold_disk.verified_epoch_descriptor().unwrap().1, desc);
        assert_eq!(cold_disk.finalized_window_record(1).unwrap().1.payload, env0_payload);

        // (c) Cold restart with EMPTY RAM (no disk archive at all), recovering via finalized L1 tx history pinned to VaultV3.inbox_chain!
        let cold_empty = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap();
        assert_eq!(cold_empty.finalized_window_record(1).unwrap().1.payload, env0_payload);

        // (d) Poisoned/stale-fork unverified archive hint MUST NOT break recovery when finalized L1 history exists:
        //     `finalized_consumed_record` evicts the bad hint, recovers authentic seq 1 from finalized history, and verifies it!
        let bad_arch = Arc::new(FinalizedInboxArchive::default());
        let mut bad_rec1 = rec1.clone();
        bad_rec1.payload[0] ^= 1;
        bad_arch.record_inbox(rec0.clone()).unwrap();
        bad_arch.record_inbox(bad_rec1).unwrap();
        let cold_tampered = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap().with_inbox_archive(bad_arch.clone());
        assert_eq!(cold_tampered.finalized_window_record(1).unwrap().1.payload, env0_payload);
        assert!(bad_arch.is_inbox_verified(1));
        assert_eq!(bad_arch.inbox(1).unwrap().payload, rec1.payload);

        // (e) Third-party close_consumed after settle_receipt_only: rival takes V3_FORCED_FEE, cold restart STILL replays!
        let (seq2, _, env2_payload) = l
            .seal_window_ticket_with_descriptor(&desc, &cols, back, 0, Some(back), b"forced-order-2", &[0x29; 32], None)
            .unwrap();
        assert_eq!(seq2, 2);
        let frame2 = l.settlement_frame([0x93; 32], &[], 3, None).unwrap();
        let receipt2 = [0x94; 32];
        l.rpc.put(&receipt2, &p.decider, frame2.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt_only(receipt2, &frame2).unwrap();
        let rival_kp = Arc::new(Keypair::new_from_array([0xDD; 32]));
        l.airdrop(&rival_kp.pubkey().to_bytes(), 5_000_000).unwrap();
        let rival = InMemoryLiteSvmL1::new(l.rpc.clone(), m, Some(rival_kp.clone()), None).unwrap();
        let rival_before = rival.balance(&rival_kp.pubkey().to_bytes()).unwrap();
        rival.close_consumed(2).unwrap();
        assert!(l.account(&l.record(INBOX, 2)).unwrap().is_none());
        assert_eq!(rival.balance(&rival_kp.pubkey().to_bytes()).unwrap() + 5_000 - rival_before, FEE);
        let cold_after_rival = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap();
        assert_eq!(cold_after_rival.finalized_window_record(1).unwrap().1.payload, env0_payload);
        assert_eq!(cold_after_rival.finalized_window_record(2).unwrap().1.payload, env2_payload);
    }

    // === Part 2: Timed (K = 8 != 6, forced_fee = 500_000) — seal_l1_window_ticket sender -> vault_node.so -> committee open -> execute -> atomic SETTLE+close_consumed -> cold restart ===
    {
        const FEE: u64 = 500_000;
        const K: u8 = 8; // 256-slot windows, explicitly distinct from K = 6 default!
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            drawn: Some([0x55; 32]),
            pool: true,
            pool_lamports: 0,
            faucet_lamports: 0,
            agent_lamports: 0,
            custody: true,
            forced_fee: FEE,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 8,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net8"))
        })
        .unwrap();
        let first = Tickets::of(&made.manifest).unwrap().unwrap();
        let mut sequencer = Env::new(&made.manifest, None, &made.keys_dir).unwrap();
        let owners: Vec<_> = (0..4)
            .map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap())
            .collect();
        let members: Vec<_> = owners.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let roster = sequencer.roster;
        let setup_rounds = Arc::new(RoundSetup::new(sequencer.instance, 0, 4, 1, 0, 4, 1).unwrap());
        let deal = FlowKeyDeal::deal_seeded(*blake3::keyed_hash(&[0x55; 32], b"flow key").as_bytes(), 4, 3, 0, 0).unwrap();
        let mut steps = Vec::new();
        let mut slab_roots = Vec::new();
        let mut round_seeds = Vec::new();
        let mut check_keys = Vec::new();
        let mut locals_raw = Vec::new();
        for (i, s) in deal.seat_secrets.into_iter().enumerate() {
            let step_path = made.keys_dir.join(format!("committee-{i}.step.key"));
            let master_path = made.keys_dir.join(format!("committee-{i}.master.key"));
            let mut signer = crate::quorum_seat::SeatKeys::open(&step_path, &sequencer.inst).unwrap();
            let secret = crate::config::load_secret_32(&master_path).unwrap();
            steps.push(signer.vk(0));
            let mut tkeys = crate::tickets::Keys::new(i as u32, &BTreeSet::new());
            tkeys.enter(&roster, &secret);
            let tree = SlabJob::new(&first, 0).run(&roster, i as u32, &secret).unwrap();
            slab_roots.push(tree.root());
            tkeys.put(tree);
            round_seeds.push(RoundSeeds::generate(setup_rounds.clone(), i as u32, &secret));
            check_keys.push(s.share_prover(0, 4).unwrap().key());
            let wmaster = GgmTicketMaster::from_seed(i, 0, *blake3::keyed_hash(&secret, b"window-k8").as_bytes());
            locals_raw.push((tkeys, s, wmaster));
        }
        let rounds = Arc::new(RoundKeys {
            setup: setup_rounds,
            roots: round_seeds.iter().enumerate().map(|(i, s)| (i as u32, s.root())).collect(),
        });
        let ekeys = EpochKeys {
            committee: Quorum::each(steps, 3).unwrap(),
            members: members.clone(),
            slab: crate::tickets::slab_after(&first.slab, &roster, &[], 0, slab_roots),
            rounds: rounds.clone(),
            flow: deal.epoch_key,
            checks: FlowShareKeys { first: 0, slots: 4, keys: check_keys },
        };
        let wseed = ekeys.window_seed();
        let wsetup = Setup::new_single_use(wseed, 4).unwrap();
        let clock0: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
        let first_slab = (l1_window_of_slot(clock0.slot, K) >> 4) as u32;
        let mut wkeys = L1WindowKeys { seed: wseed, epoch: 0, threshold: 3, tickets_log2: 4, slabs_log2: 1, first_slab, roots: vec![] };
        let mut books: Vec<_> = round_seeds.into_iter().map(|s| RoundBook::new(rounds.clone(), s)).collect();
        for j in 0..4 {
            for i in 0..4 {
                let grant = books[i].seeds.grant(j as u32);
                books[j].receive(i as u32, grant);
            }
        }
        let locals: Vec<Local> = locals_raw
            .into_iter()
            .zip(books)
            .enumerate()
            .map(|(i, ((tkeys, flow, wmaster), rbook))| {
                let tree = L1WindowSeatTree::build(&wsetup, &wmaster, 4, first_slab, 1).unwrap();
                wkeys.roots.push(tree.root());
                Local { member: i as u32, tickets: tkeys, rounds: rbook, flow: vec![flow], master: wmaster, tree, files: vec![] }
            })
            .collect();
        {
            let p = made.manifest.custody.as_mut().unwrap();
            (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([1; 32], [2; 32], l1_window_key_hash(&wkeys));
            p.seal_window_log2 = K;
            made.manifest.forced_windows = None;
        }
        let m = &made.manifest;
        let p = m.custody.clone().unwrap();
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        assert_eq!((l.head().unwrap().forced_fee, l.head().unwrap().seal_window_log2), (FEE, K));

        // Start custody on 4 seats + sequencer + member.
        let mut state = DeskState::genesis(&sequencer, m).unwrap();
        let mut seats: Vec<Env> = (0..4).map(|i| Env::new(m, None, &dir.path().join(format!("s{i}"))).unwrap()).collect();
        let mut member = Env::new(m, None, &dir.path().join("mem")).unwrap();
        for (env, local) in seats.iter_mut().zip(locals.into_iter().map(Some)).chain([(&mut sequencer, None), (&mut member, None)]) {
            let mut ep = ekeys.clone().bind(env, &state, &first, L1WindowEpoch::new(wkeys.clone()).unwrap()).unwrap();
            if let Some(loc) = local {
                ep = ep.with_local(loc).unwrap();
            }
            env.start_custody(&l, ep, vec![]).unwrap();
        }

        // Persist EpochKeyDescriptor::Windowed and verify against finalized VaultV3.epoch_enc_key_hash.
        let desc = sequencer.custody_epoch().unwrap().key_descriptor(l.vault_address, K).unwrap();
        l.verify_and_record_epoch_descriptor(&desc).unwrap();

        // Build real MempoolAction::CreateAccount plaintext and seal using production `VaultClient::seal_window_ticket_with_descriptor`!
        let h0 = l.head().unwrap();
        let w0 = l1_window_of_slot(h0.slot, K);
        let cols: Vec<_> = seats
            .iter_mut()
            .map(|s| {
                let loc = s.custody_local(0).unwrap();
                loc.tree.column(&wsetup, &loc.master, w0).unwrap()
            })
            .collect();
        let owner_pk = SigningKey::from_bytes(&[0xEE; 32]).verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(owner_pk));
        const PLAIN: [u64; 4] = [1, 0, 0, 0];
        let target_acct = home_of(&vk, None, &PLAIN, 0);
        let action = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner_pk)) };
        let plain = serde_json::to_vec(&action).unwrap();
        let back = [0xC2; 32];
        l.rpc.put(&back, &[0; 32], vec![]).unwrap();

        let (seq_posted, used_window, payload) = l
            .seal_window_ticket_with_descriptor(&desc, &cols, owner_pk, 0, Some(back), &plain, &[0x77; 32], None)
            .unwrap();
        assert_eq!((seq_posted, used_window), (0, w0));
        assert_eq!(&payload[..8], &w0.to_le_bytes());
        assert_eq!(&payload[8..16], &0u64.to_le_bytes());
        let rec_posted = l.inbox_record(0).unwrap();
        assert_eq!(rec_posted.payload, payload);

        // Lock inputs and attempt window release at +100 slots (K=6 would be closed, K=8 MUST still be open!).
        let entry0: Entry = rec_posted.clone().wire().to_entry().unwrap();
        let mut pub_part = PublicPart {
            slot: 1,
            inbox: 0,
            deposits: vec![entry0.to_bytes().into()],
            prices: [1, 1, 1_000],
            epoch_key_descriptor: Some(desc.clone()),
            sealed_slots: vec![rec_posted.posted_slot],
            consumed_inbox: vec![ConsumedInboxRecord::from_record(&rec_posted)],
            ..PublicPart::default()
        };
        let signed = batch_seal(&member.instance, 0, &pub_part.inputs()).unwrap();
        let sealers = Sealers::new(&members, &Weights { total: 4, of: vec![1; 4], before: vec![] }, None);
        let votes: Vec<_> = [0usize, 1, 3]
            .map(|i| AnchorVote::Ed25519 { seat: i as u16, voter_pk: members[i], sig: owners[i].sign(&signed.to_bytes()).to_bytes() })
            .into();
        let seal = sealers.assemble(&signed, &votes).unwrap();

        l.warp_slots(100).unwrap();
        assert!(seats[0].release_window(&l, 0, &pub_part, &seal).unwrap_err().contains("still open"));

        // Warp past the 256-slot K=8 window close, open with 3-of-4 seats, and execute the CreateAccount action!
        l.warp_slots(160).unwrap();
        let (rel_cols, mut rels): (Vec<_>, Vec<_>) = seats.iter_mut().map(|s| s.release_window(&l, 0, &pub_part, &seal).unwrap()).unzip();
        rels.truncate(3);
        let given = GivenKeys { columns: rel_cols, releases: rels };
        member.open_finalized_window(&l, 0, &given).unwrap();
        let batch = assemble(&mut member, &state, &pub_part, &[], false).unwrap();
        assert_eq!(batch.script.epoch_openings, [Some(plain.clone())]);
        assert!(batch.after.ledger.get(&target_acct).is_some(), "timed forced CreateAccount must execute in ledger");

        // Atomic SETTLE + close_consumed collects V3_FORCED_FEE (500_000) in ONE tx and refunds rent!
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let payer_before = l.balance(&payer).unwrap();
        let back_before = l.balance(&back).unwrap();
        let pda_lamports = l.account(&l.record(INBOX, 0)).unwrap().unwrap().lamports;
        let frame = l.settlement_frame(dsig_solana_wire::ledger_run::bytes(&batch.after.ledger.root()), &[], 1, None).unwrap();
        let receipt = [0x99; 32];
        l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt(receipt, &frame).unwrap();
        assert!(l.account(&l.record(INBOX, 0)).unwrap().is_none());
        assert_eq!(l.balance(&payer).unwrap() + 5_000 - payer_before, FEE);
        assert_eq!(l.balance(&back).unwrap() - back_before, pda_lamports - FEE);

        // Cold restart after atomic SETTLE+close_consumed: restore DeskState (After checkpoint), verify EpochKeyDescriptor::Windowed
        // directly against finalized VaultV3.epoch_enc_key_hash, replay script via `again`, and verify closed consumed record via chain!
        let mut cold_env = Env::new(m, None, &dir.path().join("cold")).unwrap();
        let cold_state = DeskState::from_bytes(&cold_env, &batch.after.to_bytes()).unwrap();
        assert_eq!(cold_state.epoch_keys.get(&0), Some(&desc));
        let cold_arch = Arc::new(FinalizedInboxArchive::default());
        cold_arch.seed_from_desk_state(&cold_state).unwrap();
        let cold_l1 = InMemoryLiteSvmL1::new(l.rpc.clone(), m, None, None).unwrap().with_inbox_archive(cold_arch);
        let (cold_head, cold_desc) = cold_l1.verified_epoch_descriptor().unwrap();
        assert_eq!((cold_head.epoch, cold_head.seal_window_log2, cold_desc), (0, K, desc));
        let v_bytes = cold_l1.rpc.finalized_accounts(&[cold_l1.vault()]).unwrap()[0].as_ref().unwrap().data.clone();
        let v_final = vault::VaultV3::from_bytes(&v_bytes).unwrap();
        assert_eq!(cold_l1.finalized_consumed_record(&v_final, 0).unwrap().payload, payload);
        let replayed = again(&mut cold_env, &state, &batch.script, &batch.header).unwrap();
        assert_eq!(replayed.made, batch.after.made);
        assert!(replayed.ledger.get(&target_acct).is_some());
        let _ = (&mut pub_part, &mut state);
    }

    // === Part 3: 25 distinct-refund forced entries overflow Solana's 64-account tx cap: 24 closed atomically in SETTLE, 1 closed in immediate follow-up batch! ===
    {
        const FEE: u64 = 100_000;
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            forced_fee: FEE,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net25"))
        })
        .unwrap();
        let p = made.manifest.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
        p.allow_forced_public_tx = true;
        let p = p.clone();
        let m = &made.manifest;
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let mut msg25 = vec![1u8, 0, 0, 1];
        msg25.extend_from_slice(&payer);
        msg25.extend_from_slice(b"forced-25");
        for i in 0u8..25 {
            let refund = [0x40 + i; 32];
            l.rpc.put(&refund, &[0; 32], vec![]).unwrap();
            l.enqueue(Kind::Public, payer, 0, Some(refund), &msg25, None).unwrap();
        }
        let h = l.head().unwrap();
        let (atomic, overflow, skipped) = l.atomic_close_instructions(&h, 25).unwrap();
        assert_eq!((atomic.len(), overflow.len(), skipped.len()), (24, 1, 0));
        let payer_before = l.balance(&payer).unwrap();
        let frame = l.settlement_frame([0xAA; 32], &[], 25, None).unwrap();
        let receipt = [0xAB; 32];
        l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt(receipt, &frame).unwrap();
        for seq in 0u64..25 {
            assert!(l.account(&l.record(INBOX, seq)).unwrap().is_none(), "seq {seq} should be closed");
        }
        // Two transactions total (1 atomic SETTLE+24 closes + 1 follow-up close = 10_000 lamports tx fee).
        assert_eq!(l.balance(&payer).unwrap() + 10_000 - payer_before, 25 * FEE);
    }
}

/// A vault beside a verifier, with nothing in its queue.
fn opened() -> (tempfile::TempDir, crate::cli::GeneratedCluster, InMemoryLiteSvmL1) {
    opened_with(Vec::new())
}

fn opened_with(keys: Vec<vault::SettleKeyV3>) -> (tempfile::TempDir, crate::cli::GeneratedCluster, InMemoryLiteSvmL1) {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        // The room is the ledger's, so a batch here is one that a proof takes. Its key is not asked.
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    p.batch_verifiers = keys;
    // Nothing here calls the verifier, whose account has only to be a program's.
    let l = bootstrap_l1_with_verifier(&made.manifest, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    (dir, made, l)
}

/// What a node says of the vault's clocks is what the program goes by: to the last slot of the wind time it gives nothing back, and in the next the first entry that goes back freezes it. The
/// lease, which other vaults count before the wind time, is no part of it.
#[test]
fn past_the_wind_time_the_first_entry_that_goes_back_freezes_the_vault() {
    let (_dir, made, l) = opened();
    let (m, payer) = (&made.manifest, l.payer().unwrap().pubkey().to_bytes());
    let force = m.custody.as_ref().unwrap().force_window;
    let s = l.observe_vault().unwrap();
    assert!(m.lease_slots > 0 && force > 0);
    assert_eq!((s.freezes_after(), s.forced_after(), s.gives_back()), (Some(s.last_settled_slot + m.wind_slots), None, false));

    l.enqueue(Kind::Deposit, WHO, 12_000_000, None, &[], None).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!(s.forced_after(), Some(s.last_inbox_progress_slot + force));
    let says = |s: &L1VaultSnapshot| {
        let v = crate::core::vault_json(s, s.slot, None);
        (v["force_slots_left"].as_u64(), v["wind_slots_left"].as_u64(), v["deposits_waiting"].as_u64())
    };
    let of = |at: u64| Some(at - s.slot);
    assert_eq!(says(&s), (of(s.forced_after().unwrap()), of(s.freezes_after().unwrap()), Some(1)));

    // The program itself is asked, and not only what this node thinks of it.
    let give = || {
        let accounts = vault::reclaim_unconsumed_sol_v3_accounts(l.vault_address, l.record(INBOX, 0).to_bytes(), payer);
        l.send(&[l.ix(metas(accounts), vault::encode_reclaim_unconsumed_inbox_v3().to_vec())], &[l.payer().unwrap()], HEAVY_UNITS)
    };
    l.warp_slots(s.freezes_after().unwrap() - s.slot).unwrap();
    let last = l.observe_vault().unwrap();
    assert_eq!((says(&last), last.gives_back()), ((Some(0), Some(0), Some(1)), false));
    assert!(give().is_err() && l.execute_action(&L1Action::WindOut).unwrap_err().contains("nobody may freeze"));
    l.warp_slots(1).unwrap();
    let late = l.observe_vault().unwrap();
    assert!(late.gives_back() && !late.frozen);
    l.execute_action(&L1Action::WindOut).unwrap();
    let end = l.observe_vault().unwrap();
    assert!(end.frozen && end.gives_back() && end.pending_deposits.is_empty());
    assert_eq!((says(&end), l.head().unwrap().reserve), ((None, None, Some(0)), 0));
    assert_eq!(l.execute_action(&L1Action::WindOut), Ok(0), "it is frozen");

    // With nothing in the queue there is nothing to freeze it by but an account that leaves.
    let (_dir, made, l) = opened();
    l.warp_slots(made.manifest.wind_slots + 1).unwrap();
    assert!(l.execute_action(&L1Action::WindOut).unwrap_err().contains("the first account that leaves"));
}

#[test]
fn tokens_in_the_queue_go_back_and_the_queue_goes_on() {
    let (_dir, made, l) = opened();
    let m = &made.manifest;
    let p = m.custody.clone().unwrap();
    let v = l.vault_address;
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let tokens = |at: Address| u64_at(&l.account(&at.into()).unwrap().unwrap().data, 64).unwrap();

    // One mint of each token program, of six decimals and of nine.
    let (old, new) = (m.dregg_mint().unwrap(), [0x4e; 32]);
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&900u64.to_le_bytes());
    (mint[44], mint[45]) = (9, 1);
    l.rpc.put(&new, &TOKEN_2022.to_bytes(), mint).unwrap();
    let at = |mint: &Address| l.token(mint).unwrap().ata(&payer).to_bytes();
    let reserve = |mint: &Address| l.token(mint).unwrap().reserve.to_bytes();
    l.rpc.put(&at(&new), &TOKEN_2022.to_bytes(), holding(&new, &payer, 900)).unwrap();

    // Token entries return to their payer. The two lamport deposits credit distinct accounts even though
    // both recipients have the same first 31 bytes.
    let send = |kind, to, n, payload: &[u8], mint: Option<Address>| l.enqueue(kind, to, n, None, payload, mint.map(|m| (m, at(&m)))).unwrap();
    send(Kind::Deposit, NEIGHBOUR, 2_000, &[], Some(old));
    send(Kind::Deposit, WHO, 12_000_000, &[], None);
    send(Kind::Deposit, WHO, 900, &[], Some(new));
    send(Kind::Public, WHO, 1, b"a message", Some(old));
    send(Kind::Deposit, NEIGHBOUR, 3_000_000, &[], None);
    assert_eq!((tokens(at(&old)), tokens(at(&new)), tokens(reserve(&old)), tokens(reserve(&new))), (2_999, 0, 2_001, 900));

    // The batch takes in all five. Only the three token entries leave.
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let genesis = DeskState::genesis(&env, m).unwrap();
    let a = next(&mut env, &l, &genesis, 1, |_| ());
    assert_eq!((a.deposits.len(), a.after.ledger.inbox, a.after.ledger.vault), (5, 5, 15_000_000));
    for (who, balance) in [(WHO, 12_000_000), (NEIGHBOUR, 3_000_000)] {
        let held = a.after.ledger.get(&dg(&who)).unwrap().holds();
        assert_eq!(panzk_zkvm::solana_squared::net(&held, NATIVE), balance);
    }
    let back = dg(&payer);
    let gone = [
        Crossing::token_back(back, 2_000, 6, dg(&old)),
        Crossing::token_back(back, 900, 9, dg(&new)),
        Crossing::token_back(back, 1, 6, dg(&old)),
    ];
    assert_eq!(a.exits, gone.map(|x| Exit::of(&x)));
    assert!(a.batch.claims().is_empty(), "nobody has to show anything for them");
    assert_eq!(a.header.exits_total, 0);
    // Whoever reads the batch's data has the same of it.
    assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
    let read: Vec<_> = steps(&a.data).unwrap().into_iter().flat_map(|s| s.items).filter(|i| matches!(i, Item::Tokens { .. })).collect();
    assert_eq!(read[1], Item::Tokens { to: hex::encode(WHO), back: hex::encode(payer), mint: hex::encode(new), amount: "900".into(), decimals: 9 });
    assert_eq!(read.len(), 3);

    let frame = a.root_public_frame(&l, None).unwrap();
    assert_eq!((frame.statement.consumed_to, frame.statement.exits_count, frame.statement.exits_sol_total), (5, 3, 0));
    // One that says that the tokens were lamports is a batch, and not of this queue.
    let lie = next(&mut env, &l, &genesis, 1, |e| {
        if ledger_run::is_token(e.of.kind) {
            (e.of.asset, e.of.kind, e.of.what) = (NATIVE, ledger_run::VALUE, [0; 4]);
            e.brings.clear();
        }
    });
    assert_eq!(lie.deposits.len(), 5);
    assert!(lie.root_public_frame(&l, None).unwrap_err().contains("entry 0 differs"));

    let receipt = [0x81; 32];
    l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt(receipt, &frame).unwrap();
    assert_eq!((l.head().unwrap().batch, l.head().unwrap().consumed), (1, 5));

    // L1 pays the leaf that was settled and none like it: not with other decimals, more of it, for somebody else, or of the other mint, whose reserve has less.
    let exits = leaves(&a.exits).unwrap();
    assert_eq!(exits[0], ExitLeaf { mint: old, amount: 2_000, decimals: 6, recipient: payer, call_hash: [0; 32] });
    let theirs = l.token(&old).unwrap().ata(&WHO).to_bytes();
    l.rpc.put(&theirs, &TOKEN.to_bytes(), holding(&old, &WHO, 0)).unwrap();
    let (_, path) = vault::exit_v3_proof(&HostKeccak256, &v, &exits, 0);
    let claim = |x: ExitLeaf, to: Address| {
        let t = l.token(&x.mint).unwrap();
        let accounts = vault::claim_exit_spl_v3_accounts(v, l.record(OUTBOX, 0).to_bytes(), to, payer, t.reserve.to_bytes(), x.mint, t.program.to_bytes());
        l.send(&[l.ix(metas(accounts), vault::encode_claim_exit_v3(0, 0, &x, &path).to_vec())], &[l.payer().unwrap()], HEAVY_UNITS)
    };
    for (x, to) in [
        (ExitLeaf { decimals: 5, ..exits[0] }, at(&old)),
        (ExitLeaf { amount: 2_001, ..exits[0] }, at(&old)),
        (ExitLeaf { recipient: WHO, ..exits[0] }, theirs),
        (ExitLeaf { mint: new, decimals: 9, amount: 900, ..exits[0] }, at(&new)),
        (exits[0], theirs),
    ] {
        assert!(claim(x, to).is_err(), "{x:?}");
    }
    assert_eq!((tokens(reserve(&old)), tokens(reserve(&new)), tokens(theirs)), (2_001, 900, 0));

    // Each is claimed as whoever pays a batch's exits does it, and everybody has what they had.
    for index in 0..3 {
        l.execute_action(&L1Action::ClaimExit { first: 0, exits: a.exits.clone(), index }).unwrap();
        assert!(l.execute_action(&L1Action::ClaimExit { first: 0, exits: a.exits.clone(), index }).is_err(), "once");
    }
    assert_eq!((tokens(at(&old)), tokens(at(&new)), tokens(reserve(&old)), tokens(reserve(&new))), (5_000, 900, 0, 0));
    assert_eq!(l.head().unwrap().reserve, 15_000_000);

    // The queue goes on behind them.
    send(Kind::Deposit, WHO, 1_000_000, &[], None);
    let b = next(&mut env, &l, &a.after, 2, |_| ());
    assert_eq!((b.deposits.len(), b.after.ledger.vault, b.root_public_frame(&l, None).unwrap().batch), (1, 16_000_000, 1));
}

/// Who may replace a program is read of its data as Solana's loader writes it. What is not read is never "nobody".
#[test]
fn who_may_replace_a_program_is_said_or_is_not_known() {
    let of = |tail: &[u8]| [&3u32.to_le_bytes()[..], &7u64.to_le_bytes(), tail].concat();
    let up = super::super::UPGRADEABLE.to_bytes();
    let asks = |loader: &Address, held: Option<&[u8]>| super::super::authority_of(loader, held);
    assert_eq!(asks(&up, Some(&of(&[&[1][..], &WHO, &[0x7f; 9]].concat()))), Ok(Some(WHO.into())));
    assert_eq!(asks(&up, Some(&of(&[0; 40]))), Ok(None));
    assert_eq!(asks(&super::super::FINAL[1].to_bytes(), None), Ok(None));
    for held in [None, Some(&of(&[1; 5])[..]), Some(&of(&[2; 40])[..]), Some(&[0; 60][..])] {
        assert!(asks(&up, held).is_err(), "{held:?}");
    }
    assert!(asks(&WHO, Some(&of(&[0; 40]))).is_err(), "a loader that nobody here knows");

    // The five of a network, asked on the L1 inside this process, whose loader has them as it likes: each has an answer that is one of the three.
    let (_dir, made, l) = opened();
    for b in crate::vault_program::beside(&made.manifest).unwrap() {
        l.replaced_by(&b.id.into()).unwrap_or_else(|e| panic!("{}: {e}", b.so));
    }
    assert!(l.replaced_by(&WHO.into()).unwrap_err().contains("no program"));
}

/// Place receipts directly so refusals here are those of the emitted custody program.
#[test]
fn settlement_requires_an_approved_pair_and_its_path() {
    let keys: Vec<_> = (1..8).map(|i| ([40 + i; 32], [60 + i; 32])).collect();
    let (_dir, made, l) = opened_with(keys.clone());
    let p = made.manifest.custody.as_ref().unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    for (i, (owner, name)) in p.batch_keys().enumerate() {
        let receipt = [0x90 + i as u8; 32];
        let rotation = (i == 7).then_some(Rotation { committee: [99; 32], epoch_key_hash: [77; 32] });
        let frame = l.frame_to_sign(&l.head().unwrap(), [0x40 + i as u8; 32], &[], 0, rotation).unwrap();
        let place = |receipt: Address, program: Address, circuit: Address| {
            l.rpc.put(&receipt, &program, frame.statement.to_verified_receipt(&circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        };
        place(receipt, owner, name);
        let ix = l.settlement_ix(receipt, &frame).unwrap();
        let at = if rotation.is_some() { 65 } else { 1 };
        assert_eq!(ix.data.len(), at + 104);
        assert_eq!(ix.data[at..at + 8], (i as u64).to_le_bytes());
        if i == 1 || i == 7 {
            for (offset, mask, code) in [(0, 8, 339), (0, 1, 309), (8, 1, 309), (40, 1, 309), (103, 1, 309)] {
                let mut bad = ix.clone();
                bad.data[at + offset] ^= mask;
                super::qax_tests::refused(&l, bad, code);
            }
            let mut short = ix.clone();
            short.data.pop();
            super::qax_tests::refused(&l, short, 301);
            for (j, (program, circuit)) in [(owner, p.batch_circuit), (p.decider, name), (p.verifier(true), p.escape_circuit)].into_iter().enumerate() {
                // Distinct accounts keep each refusal a fresh signed transaction.
                let wrong = [0xb0 + (i * 3 + j) as u8; 32];
                place(wrong, program, circuit);
                assert!(l.settlement_ix(wrong, &frame).is_err());
                let mut bad = ix.clone();
                bad.accounts[2].pubkey = wrong.into();
                super::qax_tests::refused(&l, bad, 309);
            }
        }
        let units = l.settle_receipt(receipt, &frame).unwrap();
        assert!(units < 1_400_000);
        assert_eq!(l.head().unwrap().batch, i as u64 + 1);
        eprintln!("approved pair {i}, {} bytes, {units} CU", ix.data.len());
    }
    assert_eq!(l.head().unwrap().committee, [99; 32]);
}

/// A sample circuit exercises verifier ownership and routing. The custody benchmark
/// checks a real custody proof separately.
#[test]
fn secondary_verifier_stages_settles_and_refunds() {
    use dsig_lastproof::{circuit::sample, prover::Plan, wired};
    use panzk_zkvm::solana_squared::solana_key;
    let base = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let plan = std::fs::read_to_string(base.join("wired-9.plan")).unwrap();
    let size = plan.lines().nth(2).unwrap().split_whitespace().nth(3).unwrap().parse().unwrap();
    let (circuit, mut streams) = sample(9, 400);
    let key = wired::Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
    let program = [0xb5; 32];
    let pair = (program, key.name);
    let (_dir, made, l) = opened_with(vec![pair]);
    l.rpc.add_program(&program, &std::fs::read(base.join("wired-9.so")).unwrap()).unwrap();
    let head = l.head().unwrap();
    let frame = l.settlement_frame([0x51; 32], &[], head.consumed, None).unwrap();
    let mut words = [0u64; 39];
    words[..32].copy_from_slice(&frame.statement.to_words());
    for (&at, word) in key.circuit.statement.iter().zip(words) {
        streams[0][at as usize] = word;
    }
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    assert_eq!(statement, words);
    let bytes = [wired::statement_bytes(&statement), wired::prove(&key, &table, &statement)].concat();
    let primary = made.manifest.custody.unwrap();
    let bad = l.verify_batch_with(&bytes, size, (primary.decider, key.name)).unwrap_err();
    assert!(bad.contains("unapproved"), "{bad}");
    let receipt = l.verify_batch_with(&bytes, size, pair).unwrap();
    let checked = l.account(&receipt.into()).unwrap().unwrap();
    assert_eq!(checked.owner, program);
    assert_eq!(&checked.data[8..40], &key.name);
    let header = Header {
        instance: l.vault_address, seq: head.batch, epoch: head.epoch,
        prev_state: solana_key(&head.state), post_state: solana_key(&frame.statement.post_root),
        inbox: head.consumed, inbox_chain: head.tip,
        exits_root: panzk_zkvm::solana_squared::batch::exit_tree(&l.vault_address, head.batch, &[]).0,
        exits_total: 0, zoda: [0; 144], tip: Tip::GENESIS, trail: [0; 32],
    };
    let proof = LastProof { program, circuit: key.name, state: size, bytes };
    let work = Work::Last(settling::LastCheck { proof: &proof, flows: [&[], &[]] });
    l.settle(&header, &Warrant::Stake { block: [0; 32] }, work, false).unwrap();
    assert_eq!(l.head().unwrap().state, frame.statement.post_root);
    assert!(l.account(&receipt.into()).unwrap().is_none());
}
