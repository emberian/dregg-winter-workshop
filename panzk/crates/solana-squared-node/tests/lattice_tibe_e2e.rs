// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end tests for erasure-free adaptive lattice threshold IBE (`tibe_master_pk`, `pqtr-c1`)
//! in `solana-squared-node`:
//!
//! 1. `continuous_1024_tibe_sealed_batches_one_seat_offline`:
//!    - 1,030 continuous TIBE-sealed batches (`seq = 0..1030`) under ONE compact `tibe_master_pk`
//!      (**0 `.reg` files on disk**, **0 `GetSlotColumns` calls**, **0 per-256-batch keygen ceremonies**);
//!    - Seat 3 permanently offline across all 1,030 batches;
//!    - Full durable WAL `Lock`-before-`ω` -> `WCert` -> `Echo` -> `ζ` (with `PoolShare` erasure) ->
//!      `Comb` -> `TibeKeyPart` -> `book::assemble` ledger advancement;
//!    - Periodic malformed ciphertexts at batches 256, 512, 768, 1024 proving single `PostedKey`
//!      accounting, exact void-reserve charging, `FalseVoid` refusal, and mid-run WAL crash-restart
//!      equivocation refusal.
//! 2. `stake_weighted_seating_tibe_by_stake_zero_reg_files`:
//!    - `Seating::by_stake` (`14c40ca9b5`) on public stakes `[30, 25, 20, 15, 10]` at both 5 seats
//!      (`P_R4096_N7`) and 14 seats (`P_R4096`), verifying 0 `.reg` files, 31,297 B master PK,
//!      subset-independent opening across distinct `> 2/3`-stake quorums with offline seats, and
//!      attributable off-polynomial Byzantine blame conviction (`off_seats`).
//! 3. `proof_settled_multi_seat_tibe_on_l1` (`#[cfg(feature = "litesvm-backend")]`):
//!    - Full multi-seat `NodeCore` network (`Sequencer` + 4 `Committee` seats with seat 3 offline +
//!      `Prover` + `LightClient`) on LiteSVM (`L1ExecutionKind::in_room("open")`) with real 222-bit
//!      `P_R4096_N4` `tibe_master_pk`, **0 `.reg` files**, **0 `GetSlotColumns` round-trips**,
//!      settling a TIBE-sealed honest transfer + malformed void-reserve order by ZK proof on L1.

use std::collections::{BTreeMap, VecDeque};
use std::path::Path;

use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Committee, Lane, SealedOrder};
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::lattice_tibe::{
    PreShare, RelShare, TibeEntry, TibeInvalid, TibeKeyPart, TibeProfile, check_key_part,
};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Ledger, Moves, Root, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, net};
use solana_squared_node::book::{
    DeskState, Entry, Env, PublicPart, assemble, blind_payload, transfer_bits,
};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::slots::{Asks, Payer, Seating, slot_fees, unsealed};
use solana_squared_node::tibe::{
    self, SignedEcho, SignedOmega, SignedZeta, TibeKeys, TibeMemberSecret, TibeSender,
};
use solana_squared_node::wal::{ReplayState, Wal, WalRecord};
use solana_squared_node::wire::{BinWriter, MempoolAction, write_sealed_order};

const PLAIN: Root = [7, 0, 0, 0];
const SOL: u64 = 1_000_000_000;

fn count_reg_files(dir: &Path) -> usize {
    let mut n = 0;
    let Ok(rd) = std::fs::read_dir(dir) else { return 0 };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            n += count_reg_files(&p);
        } else if p.extension().and_then(|e| e.to_str()) == Some("reg") {
            n += 1;
        }
    }
    n
}

fn signed_transfer_payload(
    inst: &Root,
    from: &SigningKey,
    to: &SigningKey,
    from_nonce: u64,
    to_nonce: u64,
    slot: u64,
    amount: u64,
    salt: [u64; 4],
) -> Vec<u8> {
    let from_pk = from.verifying_key().to_bytes();
    let to_pk = to.verifying_key().to_bytes();
    let from_key = key_of(&from_pk);
    let to_key = key_of(&to_pk);
    let tx = tx_of(&salt, &[], [from_key, to_key].into_iter());
    let legs = [
        (from_key, -(amount as i64), from_pk, from_nonce, from),
        (to_key, amount as i64, to_pk, to_nonce, to),
    ];
    let sigs: Vec<String> = legs
        .iter()
        .map(|(k, delta, pk, nonce, sk)| {
            let c = Claim::Leg {
                tx,
                key: *k,
                commitment: PLAIN,
                moves: Moves::lamports(*delta),
                before: PLAIN,
                vk: vk_of(&VkDesc::Signer(*pk)),
                nonce: *nonce,
                slot,
            };
            hex::encode(sk.sign(&wide(&c.digest(inst).expect("leg digest"))).to_bytes())
        })
        .collect();
    let act = MempoolAction::TransferOrExit {
        from: from_key,
        to: Some(to_key),
        from_new_commitment: PLAIN,
        to_new_commitment: Some(PLAIN),
        to_new_vk: None,
        lamports: amount,
        asset: 0,
        token_amount: 0,
        fee: 0,
        salt,
        auth_hex: format!("{},{}", sigs[0], sigs[1]),
        signer_pubkey_hex: Some(format!("{},{}", hex::encode(from_pk), hex::encode(to_pk))),
        exit_recipient_hex: None,
    };
    blind_payload(&act)
}

fn malformed_void_order(
    sender: &TibeSender,
    inst: &Root,
    lane: Lane,
    anchor: &[u8; 50],
    by: &Payer<'_>,
    asks: &Asks,
    tag: u8,
) -> SealedOrder {
    let payer = by.key.verifying_key().to_bytes();
    let (lane, ticket, mut ct) = sender
        .seal_offline(lane, anchor, &payer, &[tag; 48], [tag.wrapping_add(1); 32])
        .unwrap();
    // Corrupt the KEM body so FO re-encryption strictly rejects the ciphertext (void order).
    let last = ct.len() - 1;
    ct[last] ^= 0x5A;
    sender.order(inst, by, asks, (lane, ticket, ct)).unwrap()
}

fn balance_of(state: &DeskState, sk: &SigningKey) -> i128 {
    let k = key_of(&sk.verifying_key().to_bytes());
    let Some(Account::Vk(v)) = state.ledger.get(&k) else { return 0 };
    net(&v.port, NATIVE)
}

fn nonce_of(state: &DeskState, sk: &SigningKey) -> u64 {
    let k = key_of(&sk.verifying_key().to_bytes());
    let Some(Account::Vk(v)) = state.ledger.get(&k) else { return 0 };
    v.nonce
}

#[test]
fn continuous_1024_tibe_sealed_batches_one_seat_offline() {
    let dir = tempfile::tempdir().unwrap();
    let net_dir = dir.path().join("net");
    let total_batches: u64 = 1_030;
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: total_batches + 16,
        max_rounds: 2,
        ticket_bits: 0,
        tickets: 0,
        pool: false,
        lattice_tibe: true,
        tibe_profile: Some(TibeProfile::D256Test),
        drawn: Some([0x42; 32]),
        ..KeygenOptions::new(&net_dir)
    })
    .unwrap();

    // Verify 0 `.reg` files and no `slot-keys/` directory exist anywhere on disk.
    assert!(made.manifest.slot_keys.is_none());
    assert!(made.manifest.tibe_master_pk.is_some());
    assert!(!net_dir.join("slot-keys").exists());
    assert_eq!(count_reg_files(&net_dir), 0, "lattice TIBE must emit 0 .reg files");
    let net_json = made.manifest.cipherclerk_network_json().unwrap();
    assert_eq!(net_json["tibe"]["unbounded"], true);
    assert_eq!(
        net_json["tibe"]["mpkDigest"],
        made.manifest.tibe_master_pk.as_ref().unwrap().mpk_digest_hex
    );

    let tibe = tibe::load(&made.manifest).unwrap().expect("tibe keys");
    let sender = TibeSender::new(&made.manifest).unwrap();
    let roster = made.manifest.member_pubkeys().unwrap();
    let handoff = made.manifest.handoff().unwrap();
    let mut com = Committee::staked(
        handoff,
        &roster,
        &made.manifest.stakes(),
        made.manifest.ticket_bits,
        &made.manifest.member_registrations().unwrap(),
    )
    .unwrap();
    com.slots = Some(tibe.rules());

    // Seat 3 is permanently offline for all 1,030 continuous batches.
    let online: [u32; 3] = [0, 1, 2];
    let member_keys: Vec<SigningKey> = online
        .iter()
        .map(|&m| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{m}.ed25519.key"))).unwrap())
        .collect();
    let member_secrets: Vec<TibeMemberSecret> = online
        .iter()
        .map(|&m| TibeMemberSecret::load_for(&tibe, m, &TibeMemberSecret::file(&made.keys_dir, m)).unwrap())
        .collect();
    let wal_dirs: Vec<_> = online.iter().map(|&m| dir.path().join(format!("wal-{m}"))).collect();
    let mut wals: Vec<(Wal, ReplayState)> = wal_dirs
        .iter()
        .map(|d| {
            let (w, recs) = Wal::open(d).unwrap();
            (w, ReplayState::from_records(&recs))
        })
        .collect();

    // Seed Alice, Bob, and Charlie in genesis ledger (0 initial balance), then fund via Deposit.
    let alice = SigningKey::from_bytes(&[0xA1; 32]);
    let bob = SigningKey::from_bytes(&[0xB2; 32]);
    let charlie = SigningKey::from_bytes(&[0xC3; 32]);
    let mut manifest = made.manifest.clone();
    let mut accounts: Vec<(Root, Account)> = manifest
        .genesis_ledger()
        .unwrap()
        .accounts()
        .map(|(k, a)| (*k, a.clone()))
        .collect();
    for sk in [&alice, &bob, &charlie] {
        let pk = sk.verifying_key().to_bytes();
        let v = VkAccount {
            vk: wide(&vk_of(&VkDesc::Signer(pk))),
            floor: None,
            commitment: wide(&PLAIN),
            port: vec![],
            nonce: 0,
        };
        accounts.push((key_of(&pk), Account::Vk(v)));
    }
    let ledger = Ledger::genesis(accounts, &[]).unwrap();
    manifest.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());

    let mut env = Env::new(&manifest, None, dir.path()).unwrap();
    env.key_set = tibe.key_set() as u64;
    let mut state = DeskState::genesis(&env, &manifest).unwrap();
    let fund_deposits: Vec<_> = [&alice, &bob, &charlie]
        .iter()
        .map(|sk| {
            let k = key_of(&sk.verifying_key().to_bytes());
            Entry { of: Deposit::value(200 * SOL, wide(&k)), brings: vec![] }.to_bytes().into()
        })
        .collect();
    let fund_pub = PublicPart { slot: state.tip.slot + 1, deposits: fund_deposits, ..PublicPart::default() };
    state = assemble(&mut env, &state, &fund_pub, &[], false).unwrap().after;
    let prices = Prices { byte: 1, bit: 0, margin: 0 };
    let transfer_amt = 1_000u64;
    let initial_charlie = balance_of(&state, &charlie);
    let initial_bob = balance_of(&state, &bob);
    let mut prev_root = [0u8; 50];
    let mut pair = 0u32;
    let mut expected_bob_void_paid = 0i128;

    for seq in 0..total_batches {
        let slot = state.tip.slot + 1;
        let lane = com.lane(seq, 0);
        let alice_nonce = nonce_of(&state, &alice);
        let charlie_nonce = nonce_of(&state, &charlie);
        let alice_key = key_of(&alice.verifying_key().to_bytes());
        let bob_key = key_of(&bob.verifying_key().to_bytes());
        let bob_nonce = nonce_of(&state, &bob);

        // 0 `GetSlotColumns` round-trip: seal completely offline with `tibe_master_pk` alone!
        let payload = signed_transfer_payload(
            &env.inst,
            &alice,
            &charlie,
            alice_nonce + 1, // fee leg runs before payload leg, bumping Alice's nonce by 1
            charlie_nonce,
            slot,
            transfer_amt,
            [seq, 1, 2, 3],
        );
        let asks = Asks { prices, bits: transfer_bits(2, 0), tip: 0 };
        let alice_payer = Payer { account: alice_key, key: &alice, commitment: PLAIN, nonce: alice_nonce, slot };
        let sealed_ct = sender
            .seal_offline(lane, &prev_root, &alice.verifying_key().to_bytes(), &payload, [((seq & 0xFF) as u8).wrapping_add(1); 32])
            .unwrap();
        let alice_order = sender.order(&env.inst, &alice_payer, &asks, sealed_ct).unwrap();
        let alice_ticket = alice_order.ticket;

        let has_void = seq > 0 && seq % 256 == 0;
        let mut orders = vec![alice_order];
        if has_void {
            let bob_payer = Payer { account: bob_key, key: &bob, commitment: PLAIN, nonce: bob_nonce, slot };
            let bad = malformed_void_order(&sender, &env.inst, lane, &prev_root, &bob_payer, &asks, (seq / 256) as u8);
            let void_fee = slot_fees(&prices, env.key_set, bad.ciphertext.len(), asks.bits, asks.tip).unwrap()[1];
            expected_bob_void_paid += i128::from(void_fee);
            orders.push(bad);
        }

        let public = PublicPart { slot, prices: [prices.byte, prices.bit, prices.margin], ..PublicPart::default() };
        let (batch, avail) = BlindBatch::new(lane, prev_root, pair, orders, vec![], PublicPart::digest(&public.to_bytes())).unwrap();
        // Proves unbounded `pairs = u32::MAX` cleanly passes past 256, 512, 768, 1024!
        batch.check(&com, &prev_root, pair, &[], &avail).unwrap();

        let pool = seq;
        let tibe_id = TibeKeys::batch_tibe_id(&batch);
        let id_bytes = tibe_id.to_identity_bytes();
        let salt = tibe_id.batch_id;

        // Round 1 (Prep): 3 online members deal erasure-free pool packages (seat 3 offline).
        let pkgs: Vec<_> = member_secrets.iter().map(|s| s.deal_pool(&tibe, pool)).collect();
        assert!(pkgs.len() >= tibe.setup.prep_min_qualified());

        // Round 2 (Post-lock ω): durable WAL `TibeLock` BEFORE emitting `SignedOmega`.
        let mut pool_shares_per_member = Vec::with_capacity(3);
        let mut omegas = Vec::with_capacity(3);
        for i in 0..3 {
            let (wal, replay) = &mut wals[i];
            let mut g = replay.tibe_guard.clone();
            g.bind_after_lock(tibe_id.epoch, tibe_id.seq, pool, tibe_id.batch_id).unwrap();
            let rec = WalRecord::TibeLock { epoch: tibe_id.epoch, seq: tibe_id.seq, pool, batch_id: tibe_id.batch_id };
            wal.append(&rec).unwrap();
            replay.apply(&rec);

            let ps = member_secrets[i].receive_pool(&tibe, pool, &pkgs).unwrap();
            let pre: Vec<_> = ps
                .iter()
                .map(|(seat_idx, p)| PreShare::compute(&tibe.ring, &tibe.mpk, &id_bytes, *seat_idx, pool, p))
                .collect();
            let omega = SignedOmega::sign(&member_keys[i], online[i], seq, pool, batch.root(), tibe.params(), pre);
            assert!(omega.verify(&roster, &tibe.seating, tibe.params()));
            pool_shares_per_member.push(ps);
            omegas.push(omega);
        }

        // Certify ω -> challenge polynomial w.
        let all_pre: Vec<_> = omegas.iter().flat_map(|o| o.shares.iter().cloned()).collect();
        let cw = tibe.certify_omega(&batch, pool, &all_pre, &salt).unwrap();
        assert!(cw.off_seats.is_empty());

        // Round 3 (Echo): durable WAL `TibeEcho` BEFORE emitting `SignedEcho`.
        let mut echoes = Vec::with_capacity(3);
        for i in 0..3 {
            let (wal, replay) = &mut wals[i];
            let mut g = replay.tibe_guard.clone();
            g.record_echo(pool, cw.w_digest).unwrap();
            let rec = WalRecord::TibeEcho { pool, w_digest: cw.w_digest };
            wal.append(&rec).unwrap();
            replay.apply(&rec);
            let echo = SignedEcho::sign(&member_keys[i], online[i], seq, pool, batch.root(), cw.w_digest);
            assert!(echo.verify(&roster));
            echoes.push(echo);
        }
        assert!(echoes.len() >= tibe.setup.threshold);

        // Round 4 (ζ): consume & erase `PoolShare`, durable WAL `TibeZeta` BEFORE sending `SignedZeta`.
        let mut zetas = Vec::with_capacity(3);
        for (i, ps_vec) in pool_shares_per_member.into_iter().enumerate() {
            let (wal, replay) = &mut wals[i];
            let mut g = replay.tibe_guard.clone();
            g.consume_for_zeta(pool, cw.w_digest).unwrap();
            let rel: Vec<_> = member_secrets[i]
                .seat_shares
                .iter()
                .zip(ps_vec.into_iter())
                .map(|(ms, (_seat, ps))| RelShare::compute(&tibe.ring, &tibe.mpk, pool, cw.w_digest, &cw.w, ms, &ps))
                .collect();
            let zeta = SignedZeta::sign(&member_keys[i], online[i], seq, pool, batch.root(), cw.w_digest, tibe.params(), rel);
            assert!(zeta.verify(&roster, &tibe.seating, tibe.params()));
            let rec = WalRecord::TibeZeta { seq, pool, w_digest: cw.w_digest, zeta_wire: zeta.to_bytes(tibe.params()) };
            wal.append(&rec).unwrap();
            replay.apply(&rec);
            zetas.push(zeta);
        }

        // Combine ζ -> deterministic FO `TibeKeyPart` -> open & assemble ledger batch.
        let all_rel: Vec<_> = zetas.iter().flat_map(|z| z.shares.iter().cloned()).collect();
        let comb = tibe.combine_zeta(&batch, pool, &cw.w, &all_rel, &salt).unwrap();
        assert!(comb.off_seats.is_empty());
        let part = tibe.part(&batch, &comb.key).unwrap();
        assert_eq!(part.posted_key.is_some(), has_void, "PostedKey emitted strictly iff batch has void order");
        let part_rt = TibeKeyPart::decode(&part.encode()).unwrap();
        let slotted = tibe.read(&batch, &part_rt).unwrap();

        if has_void {
            assert_eq!(slotted.iter().filter(|u| u.void).count(), 1);
            assert_eq!(slotted.iter().filter(|u| !u.void && u.holds.is_some()).count(), 1);
            // Prove `FalseVoid` refusal: attempting to mark Alice's honest order void with `PostedKey` is rejected!
            let mut forged = part_rt.clone();
            for e in &mut forged.entries {
                *e = TibeEntry::Void { ticket: e.ticket() };
            }
            let orders_vec: Vec<&SealedOrder> = batch.slotted().collect();
            let orders_owned: Vec<_> = orders_vec
                .iter()
                .map(|o| (o.ticket, o.ciphertext.as_slice(), panzk_zkvm::solana_squared::lattice_tibe::order_aad(o.ticket, &o.payer)))
                .collect();
            let order_refs: Vec<_> = orders_owned.iter().map(|(tk, ct, aad)| (*tk, *ct, aad.as_slice())).collect();
            let err = check_key_part(&tibe.ring, &tibe.mpk, &tibe.setup.key_bounds(), &id_bytes, tibe.key_set(), &order_refs, &forged).unwrap_err();
            assert_eq!(err, TibeInvalid::FalseVoid(alice_ticket), "honest order can never be marked void");
        } else {
            assert_eq!(slotted.len(), 1);
            assert!(!slotted[0].void && slotted[0].holds.is_some());
        }

        let blind = unsealed(&batch, vec![], slotted);
        let assembled = assemble(&mut env, &state, &public, &blind, false).unwrap();
        state = assembled.after;
        prev_root = batch.root();
        pair = batch.next_pair();

        // Mid-run crash-restart check on member 0 at batch 512: WAL replay strictly refuses conflicting `batch_id`!
        if seq == 512 {
            let (old_wal, _) = std::mem::replace(&mut wals[0], {
                // Placeholder replaced immediately below after drop releases file lock.
                let tmp = dir.path().join("wal-tmp");
                let (w, _) = Wal::open(&tmp).unwrap();
                (w, ReplayState::default())
            });
            drop(old_wal);
            let (reopened, recs) = Wal::open(&wal_dirs[0]).unwrap();
            let replay = ReplayState::from_records(&recs);
            let mut conflict_batch = tibe_id.batch_id;
            conflict_batch[0] ^= 0xFF;
            assert!(
                replay.tibe_guard.clone().bind_after_lock(tibe_id.epoch, seq, pool, conflict_batch).is_err(),
                "WAL replay must refuse conflicting TIBE lock binding across crash-restart"
            );
            assert!(
                replay.tibe_guard.clone().consume_for_zeta(pool, [0x99; 32]).is_err(),
                "WAL replay must refuse reusing an erased pool share for another challenge"
            );
            wals[0] = (reopened, replay);
        }
    }

    assert_eq!(pair as u64, total_batches);
    assert_eq!(
        balance_of(&state, &charlie),
        initial_charlie + i128::from(total_batches * transfer_amt),
        "all 1,030 continuous offline-sealed TIBE transfers must settle with 1 seat offline"
    );
    assert_eq!(
        balance_of(&state, &bob),
        initial_bob - expected_bob_void_paid,
        "void orders at batches 256, 512, 768, 1024 must pay exact void reserve"
    );
    println!(
        "continuous_1024_tibe_sealed_batches_one_seat_offline OK: {total_batches} continuous batches, 0 .reg files, 0 GetSlotColumns calls, 1 seat offline"
    );
}

#[test]
fn stake_weighted_seating_tibe_by_stake_zero_reg_files() {
    let stakes = [30u64, 25, 20, 15, 10];
    // 1) Public stakes [30, 25, 20, 15, 10] with 5 seats (t = 3, f = 2) under real 222-bit `P_R4096_N7`.
    let dir5 = tempfile::tempdir().unwrap();
    let net5 = dir5.path().join("net5");
    let made5 = generate_cluster_configs(&KeygenOptions {
        producers: stakes.to_vec(),
        seats: 5,
        max_seqs: 16,
        pool: false,
        tickets: 0,
        lattice_tibe: true,
        tibe_profile: Some(TibeProfile::PR4096N7),
        drawn: Some([0x55; 32]),
        ..KeygenOptions::new(&net5)
    })
    .unwrap();
    assert!(made5.manifest.slot_keys.is_none());
    assert!(!net5.join("slot-keys").exists());
    assert_eq!(count_reg_files(&net5), 0);
    let cfg5 = made5.manifest.tibe_master_pk.as_ref().unwrap();
    assert_eq!(cfg5.seating, Seating::by_stake(5, &stakes).unwrap());
    let mpk_raw = hex::decode(&cfg5.mpk_hex).unwrap();
    assert_eq!(mpk_raw.len(), 31_297, "compact P_R4096 master PK is 31,297 B (vs 27+ MB of .reg files)");

    let tibe5 = tibe::load(&made5.manifest).unwrap().unwrap();
    let sender5 = TibeSender::new(&made5.manifest).unwrap();
    let secrets5: Vec<TibeMemberSecret> = (0..5u32)
        .map(|m| TibeMemberSecret::load_for(&tibe5, m, &TibeMemberSecret::file(&made5.keys_dir, m)).unwrap())
        .collect();
    let lane = Lane { instance: tibe5.roster.instance, epoch: 0, seq: 300, round: 0 };
    let anchor = [0x11; 50];
    let payer = [0x22; 32];
    let pt = b"stake-weighted offline TIBE order past batch 256";
    let (lane, ticket, ct_bytes) = sender5.seal_offline(lane, &anchor, &payer, pt, [0x77; 32]).unwrap();

    // Open with two DIFFERENT >2/3-stake subsets ({0,1,2} = 75% stake; {0,1,3} = 70% stake) -> identical plaintext!
    let batch = BlindBatch {
        lane,
        prev: anchor,
        orders: vec![SealedOrder {
            ticket,
            payer,
            ciphertext: ct_bytes,
            bits: 100,
            tip: 0,
            fee: vec![],
            fee_signature: [0; 64],
            void: Some((vec![], [0; 64])),
            signature: [0; 64],
        }],
        pair: 300,
        next: vec![],
        public: [0; 50],
        zoda: [0; 144],
    };
    let id = TibeKeys::batch_tibe_id(&batch).to_identity_bytes();
    let salt = TibeKeys::batch_tibe_id(&batch).batch_id;
    let pkgs5: Vec<_> = [0usize, 1, 2].iter().map(|&m| secrets5[m].deal_pool(&tibe5, 300)).collect();
    let mut keys_by_subset = Vec::new();
    for subset in [[0usize, 1, 2], [0, 1, 3]] {
        let pshares: Vec<_> = subset.iter().map(|&m| secrets5[m].receive_pool(&tibe5, 300, &pkgs5).unwrap()).collect();
        let pre: Vec<_> = pshares
            .iter()
            .flat_map(|v| {
                v.iter()
                    .map(|(seat_idx, ps)| PreShare::compute(&tibe5.ring, &tibe5.mpk, &id, *seat_idx, 300, ps))
            })
            .collect();
        let cw = tibe5.certify_omega(&batch, 300, &pre, &salt).unwrap();
        let rel: Vec<_> = subset
            .iter()
            .zip(pshares.into_iter())
            .flat_map(|(&m, v)| {
                secrets5[m]
                    .seat_shares
                    .iter()
                    .zip(v.into_iter())
                    .map(|(ms, (_, ps))| RelShare::compute(&tibe5.ring, &tibe5.mpk, 300, cw.w_digest, &cw.w, ms, &ps))
                    .collect::<Vec<_>>()
            })
            .collect();
        let comb = tibe5.combine_zeta(&batch, 300, &cw.w, &rel, &salt).unwrap();
        let kp = tibe5.part(&batch, &comb.key).unwrap();
        assert!(kp.posted_key.is_none());
        let opened = tibe5.read(&batch, &kp).unwrap();
        assert!(!opened[0].void);
        keys_by_subset.push(comb.key);
    }
    assert_eq!(keys_by_subset[0], keys_by_subset[1]);

    // 2) Fine stake-weighted seating: 14 seats (`t = 10, f = 4`, real 222-bit `P_R4096`) with multi-seat shares,
    //    member 4 permanently offline DURING PREP AND EXTRACTION (4 online members hold 13/14 seats >= 5),
    //    and Byzantine blame conviction!
    let dir14 = tempfile::tempdir().unwrap();
    let net14 = dir14.path().join("net14");
    let made14 = generate_cluster_configs(&KeygenOptions {
        producers: stakes.to_vec(),
        seats: 14,
        max_seqs: 16,
        pool: false,
        tickets: 0,
        lattice_tibe: true,
        tibe_profile: Some(TibeProfile::PR4096),
        drawn: Some([0x66; 32]),
        ..KeygenOptions::new(&net14)
    })
    .unwrap();
    assert_eq!(count_reg_files(&net14), 0);
    let tibe14 = tibe::load(&made14.manifest).unwrap().unwrap();
    let want_seating14 = Seating::by_stake(14, &stakes).unwrap();
    assert_eq!(tibe14.config.seating, want_seating14);
    assert_eq!(tibe14.setup.n, want_seating14.seats.iter().sum::<u32>() as usize);
    assert_eq!(tibe14.setup.threshold, want_seating14.threshold as usize);
    let secrets14: Vec<TibeMemberSecret> = (0..5u32)
        .map(|m| TibeMemberSecret::load_for(&tibe14, m, &TibeMemberSecret::file(&made14.keys_dir, m)).unwrap())
        .collect();
    // Member 4 is offline even during Prep: 4 online members hold 13/14 seats (>= f+1 = 5)!
    let pkgs14: Vec<_> = (0..4).map(|m| secrets14[m].deal_pool(&tibe14, 700)).collect();
    let pshares14: Vec<_> = (0..4).map(|m| secrets14[m].receive_pool(&tibe14, 700, &pkgs14).unwrap()).collect();
    // Corrupt seat 0's omega share (member 0) while member 4 (1 seat) is offline: RS decoding must still succeed AND convict seat 0!
    let mut pre14: Vec<_> = (0..4)
        .flat_map(|m| {
            pshares14[m]
                .iter()
                .map(|(seat_idx, ps)| PreShare::compute(&tibe14.ring, &tibe14.mpk, &id, *seat_idx, 700, ps))
        })
        .collect();
    pre14[0].omega.0[0] = (pre14[0].omega.0[0] + 777) % tibe14.params().q;
    let cw14 = tibe14.certify_omega(&batch, 700, &pre14, &salt).unwrap();
    assert_eq!(cw14.off_seats, vec![0], "Byzantine off-polynomial seat 0 must be convicted even with member 4 offline");
}

#[cfg(feature = "litesvm-backend")]
#[test]
fn proof_settled_multi_seat_tibe_on_l1() {
    use solana_squared_node::cli::bootstrap_l1;
    use solana_squared_node::core::{BroadcastTarget, NodeCore, NodeEffect, NodeIn, execute_prover_job};
    use solana_squared_node::l1::L1Adapter as _;
    use solana_squared_node::wire::{PeerId, RpcRequest, RpcResponse};

    let built_sbf = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"
    );
    let sbf_path = std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built_sbf.into());
    let so = std::fs::read(&sbf_path).unwrap_or_else(|e| {
        panic!("SOLANA_SQUARED_SBF_SO must point to solana_squared_sbf.so (tried {:?}): {e}", sbf_path)
    });

    let dir = tempfile::tempdir().unwrap();
    let net_dir = dir.path().join("net");
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        provers: 1,
        max_seqs: 16,
        max_rounds: 4,
        ticket_bits: 0,
        tickets: 0,
        pool: false,
        execution: L1ExecutionKind::in_room("open"),
        lattice_tibe: true,
        // Real 222-bit post-quantum production profile `P_R4096_N4` (mpk = 31,297 B, 0 .reg files)!
        tibe_profile: Some(TibeProfile::PR4096N4),
        drawn: Some([0x91; 32]),
        ..KeygenOptions::new(&net_dir)
    })
    .unwrap();
    assert!(made.manifest.slot_keys.is_none());
    assert!(made.manifest.tibe_master_pk.is_some());
    assert_eq!(count_reg_files(&net_dir), 0, "proof-settled TIBE cluster must have 0 .reg files");

    let alice = SigningKey::from_bytes(&[0x51; 32]);
    let bob = SigningKey::from_bytes(&[0x52; 32]);
    let charlie = SigningKey::from_bytes(&[0x53; 32]);

    // Pre-create Alice, Bob, Charlie accounts in genesis ledger so L1 deposits top them up cleanly.
    let mut manifest = made.manifest.clone();
    let mut accounts: Vec<(Root, Account)> = manifest
        .genesis_ledger()
        .unwrap()
        .accounts()
        .map(|(k, a)| (*k, a.clone()))
        .collect();
    for sk in [&alice, &bob, &charlie] {
        let pk = sk.verifying_key().to_bytes();
        let v = VkAccount {
            vk: wide(&vk_of(&VkDesc::Signer(pk))),
            floor: None,
            commitment: wide(&PLAIN),
            port: vec![],
            nonce: 0,
        };
        accounts.push((key_of(&pk), Account::Vk(v)));
    }
    let ledger = Ledger::genesis(accounts, &[]).unwrap();
    manifest.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());

    let l1 = bootstrap_l1(&manifest, &so, &made.keys_dir).unwrap();
    for sk in [&alice, &bob, &charlie] {
        l1.deposit(10 * SOL, &panzk_zkvm::solana_squared::solana_key(&sk.verifying_key().to_bytes()), None).unwrap();
    }

    // Boot Sequencer + 3 online Committee members {0, 1, 2} (seat 3 permanently offline!) + Prover(0) + LightClient(0).
    let mut nodes: BTreeMap<PeerId, NodeCore> = BTreeMap::new();
    let open = |cfg_path: &Path| {
        let cfg = RoleConfig::load(cfg_path).unwrap();
        NodeCore::open(&cfg, &manifest).unwrap()
    };
    nodes.insert(PeerId::Sequencer, open(&made.sequencer));
    for m in 0..3u32 {
        nodes.insert(PeerId::Committee(m), open(&made.committee[m as usize]));
    }
    // Committee(3) is intentionally NEVER started (permanently offline)!
    nodes.insert(PeerId::Prover(0), open(&made.provers[0]));
    nodes.insert(PeerId::LightClient(0), open(&made.light_client));

    let seq_status = nodes[&PeerId::Sequencer].status();
    assert_eq!(seq_status["settled_by"], "proof");
    assert_eq!(seq_status["sealed"]["mode"], "lattice_tibe");
    assert_eq!(seq_status["sealed"]["unbounded"], true);

    let mut queue: VecDeque<(PeerId, NodeIn)> = VecDeque::new();
    let mut replies: BTreeMap<u64, Result<serde_json::Value, String>> = BTreeMap::new();
    let mut now_ms = 0u64;
    let req_id = 1u64;

    let observe_all = |nodes: &mut BTreeMap<PeerId, NodeCore>, queue: &mut VecDeque<(PeerId, NodeIn)>| {
        let snap = l1.observe_vault().unwrap();
        for &p in nodes.keys() {
            queue.push_back((p, NodeIn::L1Observed(snap.clone())));
        }
    };

    let pump = |nodes: &mut BTreeMap<PeerId, NodeCore>,
                queue: &mut VecDeque<(PeerId, NodeIn)>,
                replies: &mut BTreeMap<u64, Result<serde_json::Value, String>>,
                now_ms: &mut u64,
                steps: usize,
                done: &dyn Fn(&BTreeMap<PeerId, NodeCore>, &BTreeMap<u64, Result<serde_json::Value, String>>) -> bool| {
        for _ in 0..steps {
            if done(nodes, replies) {
                return;
            }
            *now_ms += 200;
            let snap = l1.observe_vault().unwrap();
            for &p in nodes.keys() {
                queue.push_back((p, NodeIn::L1Observed(snap.clone())));
                queue.push_back((p, NodeIn::Tick { now_ms: *now_ms, l1_slot: snap.slot }));
            }
            let mut guard = 0;
            while let Some((to, ev)) = queue.pop_front() {
                guard += 1;
                assert!(guard < 20_000, "message loop runaway");
                let Some(node) = nodes.get_mut(&to) else { continue };
                let effects = match node.handle(ev) {
                    Ok(e) => e,
                    Err(e) => {
                        eprintln!("[t={}] {to:?} refused: {e}", *now_ms);
                        continue;
                    }
                };
                for eff in effects {
                    match eff {
                        NodeEffect::Send { to: dst, msg } => {
                            if nodes.contains_key(&dst) {
                                queue.push_back((dst, NodeIn::Net { from: to, msg }));
                            }
                        }
                        NodeEffect::Broadcast { target, msg } => {
                            let dsts: Vec<PeerId> = nodes
                                .keys()
                                .copied()
                                .filter(|&q| {
                                    q != to
                                        && match target {
                                            BroadcastTarget::AllCommittee => matches!(q, PeerId::Committee(_)),
                                            BroadcastTarget::AllProducers => matches!(q, PeerId::Producer(_)),
                                            BroadcastTarget::AllProvers => matches!(q, PeerId::Prover(_)),
                                            BroadcastTarget::AllWatchtowers => matches!(q, PeerId::Watchtower(_)),
                                            BroadcastTarget::AllLightClients => matches!(q, PeerId::LightClient(_)),
                                        }
                                })
                                .collect();
                            for dst in dsts {
                                queue.push_back((dst, NodeIn::Net { from: to, msg: msg.clone() }));
                            }
                        }
                        NodeEffect::RpcReply { req_id, resp } => {
                            let r = match resp {
                                RpcResponse::Ok(v) => Ok(v),
                                RpcResponse::Err(e) => Err(e),
                            };
                            replies.insert(req_id, r);
                        }
                        NodeEffect::RunProverJob(job) => {
                            let PeerId::Prover(id) = to else { panic!("prover job on {to:?}") };
                            let out = execute_prover_job(&job, manifest.bin_profile(), id, false).unwrap();
                            queue.push_back((to, NodeIn::ProverCompleted(out)));
                        }
                        NodeEffect::SubmitL1(action) => {
                            if let Err(e) = l1.execute_action(&action) {
                                eprintln!("[t={}] {to:?} SubmitL1 error: {e}", *now_ms);
                            }
                            let snap = l1.observe_vault().unwrap();
                            for &p in nodes.keys() {
                                queue.push_back((p, NodeIn::L1Observed(snap.clone())));
                            }
                        }
                        NodeEffect::MakeKeys(job) => {
                            let done = job.run().unwrap();
                            queue.push_back((to, NodeIn::KeysMade(done)));
                        }
                        NodeEffect::Check { id, jobs } => {
                            jobs.run();
                            queue.push_back((to, NodeIn::Checked { id }));
                        }
                        NodeEffect::WsBroadcast(_) | NodeEffect::Proofs(_) | NodeEffect::ProveSlot(_) | NodeEffect::LookAtL1 | NodeEffect::Sitting(_) => {}
                    }
                }
            }
        }
    };

    // Advance L1 past genesis slot 0 so ledger slot 1 > head.tip.slot (0) is due to propose batch 0.
    l1.warp_slots(manifest.slot_len).unwrap();
    observe_all(&mut nodes, &mut queue);
    // 1. Settle batch 0 on L1 so deposits for Alice, Bob, Charlie are live in the proof-settled ledger.
    pump(&mut nodes, &mut queue, &mut replies, &mut now_ms, 200, &|nodes, _| {
        l1.observe_vault().unwrap().seq >= 1 && nodes[&PeerId::Sequencer].head().unwrap().seq >= 1
    });
    assert!(
        l1.observe_vault().unwrap().seq >= 1,
        "initial deposit batch must settle on proof-settled L1; seq_status={}",
        nodes[&PeerId::Sequencer].status()
    );

    // Advance L1 by one ledger slot so batch 1 (slot = head.tip.slot + 1) is immediately eligible.
    l1.warp_slots(manifest.slot_len).unwrap();
    observe_all(&mut nodes, &mut queue);

    // 2. Seal Alice's honest transfer + Bob's malformed void order COMPLETELY OFFLINE (0 `GetSlotColumns` calls!).
    let sender = TibeSender::new(&manifest).unwrap();
    let seq_node = &nodes[&PeerId::Sequencer];
    let head = seq_node.head().unwrap();
    let target_seq = head.seq;
    let slot = head.tip.slot + 1;
    let st = seq_node.status();
    let anchor_hex = st["slot_orders"]["anchor_hex"].as_str().unwrap();
    let anchor: [u8; 50] = hex::decode(anchor_hex).unwrap().try_into().unwrap();
    let lane = seq_node.committee().lane(target_seq, 0);
    let prices_v = &st["prices"];
    let prices = Prices {
        byte: prices_v["byte"].as_u64().unwrap(),
        bit: prices_v["bit"].as_u64().unwrap(),
        margin: prices_v["margin"].as_u64().unwrap(),
    };
    let inst = seq_node.env().inst;
    let asks = Asks { prices, bits: transfer_bits(2, 0), tip: 0 };

    let transfer_amt = 2_000_000u64;
    let charlie_before = balance_of(head, &charlie);
    let alice_before = balance_of(head, &alice);
    let bob_before = balance_of(head, &bob);

    let alice_nonce = nonce_of(head, &alice);
    let charlie_nonce = nonce_of(head, &charlie);
    let payload = signed_transfer_payload(&inst, &alice, &charlie, alice_nonce + 1, charlie_nonce, slot, transfer_amt, [target_seq, 9, 8, 7]);
    let alice_payer = Payer { account: key_of(&alice.verifying_key().to_bytes()), key: &alice, commitment: PLAIN, nonce: alice_nonce, slot };
    let ct = sender.seal_offline(lane, &anchor, &alice.verifying_key().to_bytes(), &payload, [0x31; 32]).unwrap();
    let alice_order = sender.order(&inst, &alice_payer, &asks, ct).unwrap();
    let alice_regular_fee = slot_fees(&prices, sender.keys.key_set() as u64, alice_order.ciphertext.len(), asks.bits, asks.tip).unwrap()[0];

    let bob_nonce = nonce_of(head, &bob);
    let bob_payer = Payer { account: key_of(&bob.verifying_key().to_bytes()), key: &bob, commitment: PLAIN, nonce: bob_nonce, slot };
    let bob_order = malformed_void_order(&sender, &inst, lane, &anchor, &bob_payer, &asks, 0x7E);
    let bob_void_fee = slot_fees(&prices, sender.keys.key_set() as u64, bob_order.ciphertext.len(), asks.bits, asks.tip).unwrap()[1];

    let to_action = |o: &SealedOrder| {
        let mut w = BinWriter::new();
        write_sealed_order(&mut w, o);
        MempoolAction::SubmitBlindOrder {
            lane_hex: hex::encode(lane.bytes()),
            order_wire_hex: hex::encode(w.finish()),
        }
    };
    let id_alice = req_id;
    let id_bob = req_id + 1;
    queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: id_alice, req: RpcRequest::SubmitAction { action: to_action(&alice_order) } }));
    queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: id_bob, req: RpcRequest::SubmitAction { action: to_action(&bob_order) } }));

    // 3. Run full proof-settled multi-seat protocol (`P_R4096_N4`, 1 seat offline) until L1 settles `target_seq`!
    pump(&mut nodes, &mut queue, &mut replies, &mut now_ms, 400, &|nodes, replies| {
        l1.observe_vault().unwrap().seq > target_seq
            && replies.contains_key(&id_alice)
            && replies.contains_key(&id_bob)
            && nodes[&PeerId::LightClient(0)].status()["batches"].as_u64() > Some(target_seq)
    });

    assert!(replies.get(&id_alice).is_some_and(Result::is_ok), "alice reply: {:?}", replies.get(&id_alice));
    assert!(replies.get(&id_bob).is_some_and(Result::is_ok), "bob reply: {:?}", replies.get(&id_bob));
    assert!(
        l1.observe_vault().unwrap().seq > target_seq,
        "TIBE-sealed batch must settle by ZK proof on L1; seq_status={}",
        nodes[&PeerId::Sequencer].status()
    );

    let after = nodes[&PeerId::Sequencer].head().unwrap();
    assert_eq!(balance_of(after, &charlie), charlie_before + i128::from(transfer_amt), "honest TIBE transfer executed on proof-settled L1");
    assert_eq!(
        balance_of(after, &alice),
        alice_before - i128::from(transfer_amt + alice_regular_fee),
        "honest Alice paid regular fee only (0 void reserve)"
    );
    assert_eq!(
        balance_of(after, &bob),
        bob_before - i128::from(bob_void_fee),
        "malformed Bob paid exact void reserve"
    );

    // 4. Verify durable WAL restart safety on Committee(0): conflicting `TibeLockOmega` at `target_seq` is strictly refused!
    let c0_cfg = RoleConfig::load(&made.committee[0]).unwrap();
    drop(nodes.remove(&PeerId::Committee(0)));
    let (wal0, recs0) = Wal::open(&c0_cfg.wal_dir).unwrap();
    let replay0 = ReplayState::from_records(&recs0);
    drop(wal0);
    assert!(replay0.tibe_locks.contains_key(&(0, target_seq)), "Committee(0) WAL persisted TibeLock");
    assert!(replay0.tibe_consumed.contains_key(&target_seq), "Committee(0) WAL persisted TibeZeta pool consumption");
    assert!(
        replay0.tibe_guard.clone().bind_after_lock(0, target_seq, target_seq, [0xEE; 32]).is_err(),
        "Committee(0) refuses conflicting batch binding at target_seq after restart"
    );

    println!(
        "proof_settled_multi_seat_tibe_on_l1 OK: P_R4096_N4 settled seq {target_seq} on L1 by ZK proof with seat 3 offline, 0 .reg files, 0 GetSlotColumns calls"
    );
}
