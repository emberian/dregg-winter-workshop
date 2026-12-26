// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end tests wiring Regime A (`LatticePoolThreshold`), Regime B (`PuncturableWotsQuorum`),
//! and 1-Slot Pre-Staged Encrypted Envelope Tickets (`prestaged`) through `VoucherMember`,
//! `Combiner`, `Aggregate`, and `floor::State`.

mod common;

use std::collections::BTreeSet;
use std::time::Instant;

use common::*;
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, DeviceKeys, Proven, SigClaim};
use pqtr_core::keccak;
use pqtr_sched::{Commitment, OneTimeKey, PublishedKey, Release};
use wallet_authority::pq_threshold::{
    LatticePoolThreshold, LatticeSeatSigner, LatticeSignature, LatticeVerifyKey, PoolLockCertificate,
    PuncturableWotsQuorum, PuncturableWotsSeat, Seat, Winternitz, deal_lattice_committee,
    deal_lattice_pool, verify_lattice_signature,
};
use wallet_authority::prestaged::{
    AeadCipher, BlockRef, ChildBlock, IntentBounds, PayloadStatus, PreStagedTicketMachine,
    SlotThresholdMember, TicketOutcome, TicketTier, envelope_signing_digest, late_auth_holders, stage_envelope_ticket,
};
use wallet_authority::settle::{COMMITTEE_CTX, Checked, Combiner, ThresholdScheme, VoucherMember};
use wallet_authority::*;
use zeroize::Zeroizing;

const T0: u64 = 24 * HOUR;

fn setup_wallet() -> (Charter, State, DeviceKeys, Vec<Device>) {
    let devs: Vec<Device> = (0..3).map(|i| Device::new(0x20 + i)).collect();
    let wits: Vec<Device> = (0..4).map(|i| Device::new(0x50 + i)).collect();
    let clocks: Vec<Authorities> = (1..4).map(Authorities::clock).collect();
    let guardians: Vec<Authorities> = (11..14).map(Authorities::guardian).collect();
    let mut ring = DeviceKeys::default();
    for d in devs.iter().chain(&wits) {
        ring.add(&d.pk).unwrap();
    }
    let ch = charter(
        &wits.iter().collect::<Vec<_>>(),
        &clocks.iter().collect::<Vec<_>>(),
        &guardians.iter().collect::<Vec<_>>(),
    );
    let ks = Keys::thresholds(devs.iter().map(Device::authority).collect(), [1, 2, 2]).unwrap();
    let st = State::genesis(&ch, ks, limits(), T0).unwrap();
    (ch, st, ring, devs)
}

fn spend_envelope(charter: &Charter, state: &State, dev: &Device, dev_idx: u8, amount: u64) -> Envelope {
    let turn = Turn::Spend {
        hot: true,
        payload: usdc(SHOP, amount),
        quote: None,
    };
    let digest = state.signing_digest(charter, &turn).unwrap();
    Envelope {
        turn,
        approval: vec![(dev_idx, dev.sign(&digest))],
        witnesses: vec![],
    }
}

#[test]
fn regime_a_voucher_member_pool_lock_cert_combiner_and_restart_safety() {
    let dir = tempfile::tempdir().unwrap();
    let (ch, st, ring, devs) = setup_wallet();

    let n = 4usize;
    let need = 3usize;
    let dealers: Vec<Seat> = (0..3).collect();
    let rho = keccak(&[b"e2e/lattice/rho/v1"]);
    let seed = keccak(&[b"e2e/lattice/ceremony/v1"]);
    let (committee, key_shares) = deal_lattice_committee(n, need, &dealers, rho, &seed).unwrap();
    let (pool0_pub, pool0_shares) = deal_lattice_pool(&committee, 0, &keccak(&[b"e2e/lattice/pool/0"]));
    let (pool1_pub, pool1_shares) = deal_lattice_pool(&committee, 1, &keccak(&[b"e2e/lattice/pool/1"]));
    assert_eq!(committee.vk.encode().len(), LatticeVerifyKey::WIRE_LEN);

    let scheme = LatticePoolThreshold::new(committee.clone(), [pool0_pub, pool1_pub]).unwrap();
    let roster_devs: Vec<Device> = (0..n as u8).map(|i| Device::new(0xA0 + i)).collect();
    let roster_pks: Vec<Vec<u8>> = roster_devs.iter().map(|d| d.pk.clone()).collect();

    let mut signers: Vec<LatticeSeatSigner> = key_shares
        .into_iter()
        .zip(pool0_shares.into_iter().zip(pool1_shares))
        .map(|(ks, (p0, p1))| LatticeSeatSigner::new(ks, committee.vk_digest, [p0, p1]).unwrap())
        .collect();

    let turn_path = |i: usize| dir.path().join(format!("turn_{i}.wal"));
    let pool_path = |i: usize| dir.path().join(format!("pool_{i}.wal"));
    let mut members: Vec<VoucherMember> = (0..n)
        .map(|i| {
            VoucherMember::create_with_pool_log(
                i as u8,
                ch.clone(),
                st.clone(),
                turn_path(i),
                [0x10 + i as u8; 32],
                pool_path(i),
                [0x20 + i as u8; 32],
            )
            .unwrap()
        })
        .collect();

    let env_a = spend_envelope(&ch, &st, &devs[2], 2, 400);
    let env_conflict = spend_envelope(&ch, &st, &devs[2], 2, 401);
    let expires = T0 + HOUR;
    let lock_a = members[0].lock(&ring, &env_a, expires).unwrap();
    let lock_conflict = members[0].lock(&ring, &env_conflict, expires).unwrap();
    let digest_a = lock_a.digest();

    // Phase 1: pre-sign lock quorum on pool 0.
    let mut locks = Vec::new();
    for i in 0..3 {
        let l = members[i]
            .lock_lattice_pool(&ring, &env_a, &lock_a, 0, &committee.vk_digest, |stmt| {
                roster_devs[i].raw(stmt, COMMITTEE_CTX)
            })
            .unwrap();
        // Idempotent retry on exact same lock succeeds; conflicting lock on pool 0 is refused.
        let _ = members[i]
            .lock_lattice_pool(&ring, &env_a, &lock_a, 0, &committee.vk_digest, |stmt| {
                roster_devs[i].raw(stmt, COMMITTEE_CTX)
            })
            .unwrap();
        assert!(
            members[i]
                .lock_lattice_pool(&ring, &env_conflict, &lock_conflict, 0, &committee.vk_digest, |stmt| {
                    roster_devs[i].raw(stmt, COMMITTEE_CTX)
                })
                .is_err()
        );
        locks.push(l);
    }

    let cert = PoolLockCertificate::collect(&scheme, &roster_pks, 0, lock_a.turn, digest_a, &locks).unwrap();
    assert!(cert.verify(&scheme, &roster_pks));

    // Phase 2: emit partial shares (including member 3 who was NOT in the lock quorum, via valid cert!)
    // and combine into a 9,256-byte O(1) LatticeSignature through Combiner.
    let mut combiner = Combiner::new(&scheme, lock_a.clone(), usdc(SHOP, 400), &st.limits).unwrap();
    for i in [0usize, 1, 3] {
        let pv = members[i]
            .share_lattice(
                &ring,
                &env_a,
                &Proven::default(),
                &lock_a,
                &scheme,
                &roster_pks,
                0,
                &cert,
                &mut signers[i],
            )
            .unwrap();
        assert!(!signers[i].has_pool(0), "pool 0 share erased in RAM after signing");
        combiner.add(pv).unwrap();
    }
    members[2].follow(&ring, &env_a, &Proven::default()).unwrap();

    let combined = combiner.combine().unwrap();
    let wire = combined.signature.encode().unwrap();
    assert_eq!(wire.len(), LatticeSignature::WIRE_LEN);
    assert_eq!(wire.len(), 9_256);
    let msg_a = combined.payload.signing_bytes(&st.limits).unwrap();
    assert!(verify_lattice_signature(&committee.vk, &msg_a, &combined.signature));

    // Crash & restart member 0 with anti-rollback checkpoints on both WALs:
    // pool 0 cannot be reused even if an attacker reloads the old pre-sign pool share.
    let turn_floor = members[0].checkpoint();
    let pool_floor = members[0].pool_checkpoint().unwrap();
    let m0_state = members[0].state().clone();
    drop(members.remove(0));
    let mut m0_reopened = VoucherMember::open_with_pool_log(
        0,
        ch.clone(),
        m0_state.clone(),
        turn_path(0),
        [0x10; 32],
        turn_floor,
        pool_path(0),
        [0x20; 32],
        pool_floor,
    )
    .unwrap();
    let env_b = spend_envelope(&ch, &m0_state, &devs[2], 2, 300);
    let lock_b = m0_reopened.lock(&ring, &env_b, expires).unwrap();
    assert!(
        m0_reopened
            .lock_lattice_pool(&ring, &env_b, &lock_b, 0, &committee.vk_digest, |stmt| {
                roster_devs[0].raw(stmt, COMMITTEE_CTX)
            })
            .is_err(),
        "pool 0 permanently latched as SPENT across restart"
    );
}

#[test]
fn regime_b_voucher_member_share_wots_and_combiner_e2e() {
    let dir = tempfile::tempdir().unwrap();
    let (ch, st, ring, devs) = setup_wallet();

    let mut seats = Vec::new();
    let mut roots = Vec::new();
    let mut members = Vec::new();
    for i in 0..4u32 {
        let wots_path = dir.path().join(format!("wots_seat_{i}.wal"));
        let secret = Zeroizing::new(keccak(&[b"e2e/wots/secret", &i.to_le_bytes()]));
        let seat = PuncturableWotsSeat::create(&wots_path, [0x40 + i as u8; 32], secret, 1, 7, i, 32, Winternitz::W256).unwrap();
        roots.push(seat.epoch_root());
        seats.push(seat);

        let turn_path = dir.path().join(format!("wots_member_{i}.wal"));
        members.push(
            VoucherMember::create(i as u8, ch.clone(), st.clone(), turn_path, [0x50 + i as u8; 32]).unwrap(),
        );
    }

    let scheme = PuncturableWotsQuorum::new(roots, 3).unwrap();
    let env = spend_envelope(&ch, &st, &devs[2], 2, 250);
    let lock = members[0].lock(&ring, &env, T0 + HOUR).unwrap();

    let mut combiner = Combiner::new(&scheme, lock.clone(), usdc(SHOP, 250), &st.limits).unwrap();
    for i in 0..3 {
        let pv = members[i]
            .share_wots(&ring, &env, &Proven::default(), &lock, &mut seats[i], 0)
            .unwrap();
        assert!(!seats[i].holds_slot(0), "slot 0 punctured on disk and RAM before share emission");
        combiner.add(pv).unwrap();
    }

    let combined = combiner.combine().unwrap();
    let wire = combined.signature.encode().unwrap();
    assert_eq!(wire.len(), 2_606);

    let msg = combined.payload.signing_bytes(&st.limits).unwrap();
    let t0 = Instant::now();
    for _ in 0..20 {
        assert!(scheme.verify(&msg, &combined.signature));
    }
    println!(
        "Regime B PuncturableWotsQuorum (n=4, t=3, w=256): {} B, verify avg {:?}",
        wire.len(),
        t0.elapsed() / 20
    );
}

#[test]
fn prestaged_max_gas_freeze_revocation_stripped_aggregate_and_measurements() {
    let (ch, mut st, ring, devs) = setup_wallet();
    let bounds = IntentBounds {
        allowed_targets: vec![Party::Solana(AMM), Party::Evm { chain_id: 1, address: ROUTER }],
        allowed_sell_assets: vec![Asset::Sol, Asset::Spl(USDC), Asset::EvmNative(1), dai()],
        max_spend_delta: 10u128.pow(16),
        min_out_floor: Some((Asset::Spl(BONK), 490)),
        allow_approvals: false,
        expires_slot: 110,
    };

    // 1. Stage-0 ticket with STRIPPED ML-DSA-65 approval verified via Aggregate::prove!
    let ticket_id = [0x61; 32];
    let ots_seed = Zeroizing::new([0x62; 32]);
    let ots_pk = OneTimeKey::from_seed(ots_seed.clone()).holder();
    let k_ticket = Zeroizing::new([0x63; 32]);
    let k_late = Zeroizing::new([0x64; 32]);
    let late_seed = Zeroizing::new([0x66; 32]);
    let env_salt = [0x65; 32];
    let sig_digest = envelope_signing_digest(
        &ch,
        &st,
        &ticket_id,
        200_000,
        &ots_pk,
        TicketTier::Standard,
        AeadCipher::ChaCha20Poly1305,
        &k_late,
        &late_auth_holders(&late_seed, &ticket_id),
        &env_salt,
        &bounds,
    );
    let (p0, s0) = devs[0].strip(&sig_digest);
    let (p1, s1) = devs[1].strip(&sig_digest);
    let claims = vec![
        SigClaim {
            device: devs[0].digest(),
            signed: sig_digest,
            c_tilde: match p0 {
                Proof::Stripped(c) => c,
                _ => unreachable!(),
            },
        },
        SigClaim {
            device: devs[1].digest(),
            signed: sig_digest,
            c_tilde: match p1 {
                Proof::Stripped(c) => c,
                _ => unreachable!(),
            },
        },
    ];
    let agg = Aggregate::prove(&ring, &claims, &[s0, s1], [0x33; 32]).unwrap();
    let proven = agg.proven(&ring, &claims).unwrap();

    let (ticket, sidecar, mut watcher, mut trader) = stage_envelope_ticket(
        &ch,
        &st,
        &ring,
        ticket_id,
        200_000,
        ots_seed,
        k_ticket,
        k_late,
        late_seed,
        env_salt,
        TicketTier::Standard,
        AeadCipher::ChaCha20Poly1305,
        bounds.clone(),
        vec![(0, p0), (1, p1)],
        vec![],
    )
    .unwrap();

    let mut committee: Vec<SlotThresholdMember> = (0..4u32)
        .map(|m| SlotThresholdMember::new(m, Zeroizing::new([0x80 + m as u8; 32]), 1, 1, 100..105).unwrap())
        .collect();
    let slot_keys: Vec<_> = committee.iter().map(|m| m.publish_slot_key(1, 1, 100).unwrap()).collect();
    let b_n = BlockRef { slot: 100, blockhash: [0x90; 32] };
    let etx = watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();
    let y_blob = trader.encrypt_fresh_intent(b_n, 0, &amm_swap(500, 495), Some(&quote())).unwrap();
    let releases: Vec<_> = committee[..3]
        .iter_mut()
        .map(|m| m.release_and_erase_slot(1, 1, 100).unwrap())
        .collect();

    println!(
        "Pre-staged ticket sizes: PreStagedTicket={} B, c_sidecar(stripped)={} B, encapsulated_k_ticket={} B, y_blob={} B",
        ticket.canonical_bytes().len(),
        sidecar.c_sidecar.len(),
        etx.encapsulated_k_ticket.len(),
        y_blob.0.len()
    );

    // Without the Aggregate `Proven` witness, Stage 3 refuses the stripped Stage-0 approval cleanly.
    let before = st.clone();
    let mut m_unproven = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
    m_unproven.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
    m_unproven
        .on_child_block(ChildBlock {
            slot: 101,
            blockhash: [0x91; 32],
            parent_hash: b_n.blockhash,
            etx_seen: true,
            payload_status: PayloadStatus::Valid,
            inbox: vec![y_blob.clone()],
        })
        .unwrap();
    let mut c_unp = BTreeSet::new();
    let unp_out = m_unproven
        .execute_top_of_block(102, 3, &slot_keys, &releases, &ch, &mut st, &ring, &Proven::default(), &mut c_unp)
        .unwrap();
    assert!(matches!(unp_out, TicketOutcome::RejectedWalletPolicy(Refusal::Aggregate(_))));
    assert_eq!(st, before);

    // 2. max_gas enforcement: EVM swap requesting 100_000 gas against a ticket with max_gas = 50_000 is rejected.
    let small_gas_id = [0x71; 32];
    let small_ots_seed = Zeroizing::new([0x72; 32]);
    let small_ots_pk = OneTimeKey::from_seed(small_ots_seed.clone()).holder();
    let small_digest = envelope_signing_digest(
        &ch,
        &st,
        &small_gas_id,
        50_000,
        &small_ots_pk,
        TicketTier::Standard,
        AeadCipher::Shake256,
        &[0x74; 32],
        &late_auth_holders(&[0x76; 32], &small_gas_id),
        &[0x75; 32],
        &bounds,
    );
    let (small_ticket, small_sidecar, mut small_watcher, mut small_trader) = stage_envelope_ticket(
        &ch,
        &st,
        &ring,
        small_gas_id,
        50_000,
        small_ots_seed,
        Zeroizing::new([0x73; 32]),
        Zeroizing::new([0x74; 32]),
        Zeroizing::new([0x76; 32]),
        [0x75; 32],
        TicketTier::Standard,
        AeadCipher::Shake256,
        bounds,
        vec![(0, devs[0].sign(&small_digest)), (1, devs[1].sign(&small_digest))],
        vec![],
    )
    .unwrap();
    let small_etx = small_watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();
    let big_gas_blob = small_trader.encrypt_fresh_intent(b_n, 0, &evm_swap(500, 495), Some(&quote())).unwrap();
    let mut m_gas = PreStagedTicketMachine::new(small_ticket, small_sidecar).unwrap();
    m_gas.admit_stage1_etx(1, 1, b_n, small_etx).unwrap();
    m_gas
        .on_child_block(ChildBlock {
            slot: 101,
            blockhash: [0x92; 32],
            parent_hash: b_n.blockhash,
            etx_seen: true,
            payload_status: PayloadStatus::Valid,
            inbox: vec![big_gas_blob],
        })
        .unwrap();
    let mut c_gas = BTreeSet::new();
    let gas_out = m_gas
        .execute_top_of_block(102, 3, &slot_keys, &releases, &ch, &mut st, &ring, &Proven::default(), &mut c_gas)
        .unwrap();
    assert_eq!(
        gas_out,
        TicketOutcome::RejectedGasLimitExceeded {
            got_gas: 100_000,
            max_gas: 50_000
        }
    );
    assert_eq!(st, before);

    // 3. With `Proven`, the stripped Stage-0 ticket executes cleanly and fast!
    let t_exec = Instant::now();
    let mut m_ok = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
    m_ok.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
    m_ok.on_child_block(ChildBlock {
        slot: 101,
        blockhash: [0x91; 32],
        parent_hash: b_n.blockhash,
        etx_seen: true,
        payload_status: PayloadStatus::Valid,
        inbox: vec![y_blob.clone()],
    })
    .unwrap();
    let mut c_ok = BTreeSet::new();
    let ok_out = m_ok
        .execute_top_of_block(102, 3, &slot_keys, &releases, &ch, &mut st, &ring, &proven, &mut c_ok)
        .unwrap();
    println!("Pre-staged Stage 1+2+3 (stripped aggregate) wall time: {:?}", t_exec.elapsed());
    assert!(matches!(ok_out, TicketOutcome::Executed { .. }));

    // 4. Freeze revokes standing hot/standard tickets (`freeze_epoch` mismatch) with zero state change.
    let freeze_digest = st.signing_digest(&ch, &Turn::Freeze).unwrap();
    let frozen_st = st
        .admit(
            &ch,
            &ring,
            &Envelope {
                turn: Turn::Freeze,
                approval: vec![(0, devs[0].sign(&freeze_digest))],
                witnesses: vec![],
            },
        )
        .unwrap()
        .settle(&Proven::default())
        .unwrap();
    let mut frozen_copy = frozen_st.clone();
    let mut m_frozen = PreStagedTicketMachine::new(ticket, sidecar).unwrap();
    m_frozen.admit_stage1_etx(1, 1, b_n, etx).unwrap();
    m_frozen
        .on_child_block(ChildBlock {
            slot: 101,
            blockhash: [0x91; 32],
            parent_hash: b_n.blockhash,
            etx_seen: true,
            payload_status: PayloadStatus::Valid,
            inbox: vec![y_blob],
        })
        .unwrap();
    let mut c_frz = BTreeSet::new();
    let frz_out = m_frozen
        .execute_top_of_block(102, 3, &slot_keys, &releases, &ch, &mut frozen_copy, &ring, &proven, &mut c_frz)
        .unwrap();
    assert_eq!(
        frz_out,
        TicketOutcome::RejectedWalletPolicy(Refusal::Approval("envelope revoked by a freeze"))
    );
    assert_eq!(frozen_copy, frozen_st);
}

/// A ticket at the top of slot 102: two devices staged it, the watcher sealed its key at slot 100, the
/// trader's swap is in the inbox of slot 101, and three of the four members of the slot committee released.
struct ReadyTicket {
    machine: PreStagedTicketMachine,
    slot_keys: Vec<(Commitment, PublishedKey)>,
    releases: Vec<Release>,
    payload: Payload,
}

fn ready_ticket(ch: &Charter, st: &State, ring: &DeviceKeys, devs: &[Device], tag: u8) -> ReadyTicket {
    let bounds = IntentBounds {
        allowed_targets: vec![Party::Solana(AMM), Party::Evm { chain_id: 1, address: ROUTER }],
        allowed_sell_assets: vec![Asset::Sol, Asset::Spl(USDC), Asset::EvmNative(1), dai()],
        max_spend_delta: 10u128.pow(16),
        min_out_floor: Some((Asset::Spl(BONK), 490)),
        allow_approvals: false,
        expires_slot: 110,
    };
    let ticket_id = [tag; 32];
    let ots_seed = Zeroizing::new([tag ^ 1; 32]);
    let ots_pk = OneTimeKey::from_seed(ots_seed.clone()).holder();
    let (k_late, late_seed, env_salt) = ([tag ^ 2; 32], [tag ^ 3; 32], [tag ^ 4; 32]);
    let digest = envelope_signing_digest(
        ch,
        st,
        &ticket_id,
        200_000,
        &ots_pk,
        TicketTier::Standard,
        AeadCipher::ChaCha20Poly1305,
        &k_late,
        &late_auth_holders(&late_seed, &ticket_id),
        &env_salt,
        &bounds,
    );
    let (ticket, sidecar, mut watcher, mut trader) = stage_envelope_ticket(
        ch,
        st,
        ring,
        ticket_id,
        200_000,
        ots_seed,
        Zeroizing::new([tag ^ 5; 32]),
        Zeroizing::new(k_late),
        Zeroizing::new(late_seed),
        env_salt,
        TicketTier::Standard,
        AeadCipher::ChaCha20Poly1305,
        bounds,
        vec![(0, devs[0].sign(&digest)), (1, devs[1].sign(&digest))],
        vec![],
    )
    .unwrap();
    let mut committee: Vec<SlotThresholdMember> = (0..4u32)
        .map(|m| SlotThresholdMember::new(m, Zeroizing::new([0x80 + m as u8; 32]), 1, 1, 100..105).unwrap())
        .collect();
    let slot_keys: Vec<_> = committee.iter().map(|m| m.publish_slot_key(1, 1, 100).unwrap()).collect();
    let b_n = BlockRef { slot: 100, blockhash: [0x90; 32] };
    let etx = watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();
    let payload = amm_swap(500, 495);
    let blob = trader.encrypt_fresh_intent(b_n, 0, &payload, Some(&quote())).unwrap();
    let mut machine = PreStagedTicketMachine::new(ticket, sidecar).unwrap();
    machine.admit_stage1_etx(1, 1, b_n, etx).unwrap();
    machine
        .on_child_block(ChildBlock {
            slot: 101,
            blockhash: [0x91; 32],
            parent_hash: b_n.blockhash,
            etx_seen: true,
            payload_status: PayloadStatus::Valid,
            inbox: vec![blob],
        })
        .unwrap();
    let releases = committee[..3].iter_mut().map(|m| m.release_and_erase_slot(1, 1, 100).unwrap()).collect();
    ReadyTicket { machine, slot_keys, releases, payload }
}

/// A wallet of three devices, a ticket two of them staged, and the trade it names carried to the chain outside
/// by the committee's voucher, under each scheme. Every member runs the ticket against its own copy of the
/// wallet and gives a share for what it saw run.
#[test]
fn a_tickets_trade_leaves_under_the_committees_voucher_in_both_schemes() {
    let dir = tempfile::tempdir().unwrap();
    let (ch, st, ring, devs) = setup_wallet();
    let expires = T0 + HOUR;
    let run = |member: &VoucherMember, ready: &ReadyTicket, consumed: &mut BTreeSet<[u8; 32]>| {
        let mut machine = ready.machine.clone();
        member.check_ticket(&mut machine, 102, 3, &ready.slot_keys, &ready.releases, &ring, &Proven::default(), consumed, expires)
    };

    // One hash-based signature a seat: `PuncturableWotsQuorum`.
    let ready = ready_ticket(&ch, &st, &ring, &devs, 0xB0);
    let (mut seats, mut roots, mut members) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..4u32 {
        let secret = Zeroizing::new(keccak(&[b"e2e/ticket/wots", &i.to_le_bytes()]));
        let seat = PuncturableWotsSeat::create(dir.path().join(format!("tw_{i}.wal")), [0x40 + i as u8; 32], secret, 1, 7, i, 32, Winternitz::W256)
            .unwrap();
        roots.push(seat.epoch_root());
        seats.push(seat);
        members.push(VoucherMember::create(i as u8, ch.clone(), st.clone(), dir.path().join(format!("tt_{i}.wal")), [0x50 + i as u8; 32]).unwrap());
    }
    let quorum = PuncturableWotsQuorum::new(roots, 3).unwrap();
    let mut consumed: Vec<BTreeSet<[u8; 32]>> = vec![BTreeSet::new(); 4];
    let mut combiner = None;
    for i in 0..3 {
        let mut machine = ready.machine.clone();
        let mut check = || members[i].check_ticket(
            &mut machine, 102, 3, &ready.slot_keys, &ready.releases, &ring, &Proven::default(), &mut consumed[i], expires,
        ).unwrap();
        let (outcome, checked) = check();
        let (cached, repeated) = check();
        assert_eq!(cached, outcome);
        assert!(repeated.is_none());
        let TicketOutcome::Executed { next_commitment, .. } = &outcome else { unreachable!() };
        assert_eq!(&checked.as_ref().unwrap().lock.after, next_commitment);
        assert!(matches!(outcome, TicketOutcome::Executed { .. }));
        let checked = checked.unwrap();
        let c = combiner.get_or_insert_with(|| Combiner::new(&quorum, checked.lock.clone(), ready.payload.clone(), &st.limits).unwrap());
        c.add(members[i].share_wots_checked(checked, &mut seats[i], 0).unwrap()).unwrap();
    }
    let voucher = combiner.unwrap().combine().unwrap();
    let message = voucher.payload.signing_bytes(&st.limits).unwrap();
    assert!(quorum.verify(&message, &voucher.signature));
    assert_eq!(members[0].state().commitment(), voucher.lock.after);
    assert_ne!(voucher.lock.after, st.commitment());
    // The ticket's number is spent on a member that ran it, and a share is for the state it was checked on.
    assert!(run(&members[0], &ready, &mut consumed[0]).is_err());
    let (_, late) = run(&members[3], &ready, &mut consumed[3]).unwrap();
    let late = late.unwrap();
    members[3].follow_checked(&late).unwrap();
    assert!(members[3].share_wots_checked(late, &mut seats[3], 0).is_err());

    // One 9,256-byte lattice signature: `LatticePoolThreshold`, under a certificate of pool locks.
    let ready = ready_ticket(&ch, &st, &ring, &devs, 0xA0);
    let (n, need) = (4usize, 3usize);
    let (committee, key_shares) =
        deal_lattice_committee(n, need, &[0, 1, 2], keccak(&[b"e2e/ticket/rho"]), &keccak(&[b"e2e/ticket/ceremony"])).unwrap();
    let (pool_pub, pool_shares) = deal_lattice_pool(&committee, 0, &keccak(&[b"e2e/ticket/pool"]));
    let scheme = LatticePoolThreshold::new(committee.clone(), [pool_pub]).unwrap();
    let roster_devs: Vec<Device> = (0..n as u8).map(|i| Device::new(0xA0 + i)).collect();
    let roster_pks: Vec<Vec<u8>> = roster_devs.iter().map(|d| d.pk.clone()).collect();
    let mut signers: Vec<LatticeSeatSigner> =
        key_shares.into_iter().zip(pool_shares).map(|(k, p)| LatticeSeatSigner::new(k, committee.vk_digest, [p]).unwrap()).collect();
    let mut members: Vec<VoucherMember> = (0..n)
        .map(|i| {
            VoucherMember::create_with_pool_log(
                i as u8,
                ch.clone(),
                st.clone(),
                dir.path().join(format!("lt_{i}.wal")),
                [0x10 + i as u8; 32],
                dir.path().join(format!("lp_{i}.wal")),
                [0x20 + i as u8; 32],
            )
            .unwrap()
        })
        .collect();
    let checked: Vec<Checked> = (0..n).map(|i| run(&members[i], &ready, &mut BTreeSet::new()).unwrap().1.unwrap()).collect();
    let lock = checked[0].lock.clone();
    assert!(checked.iter().all(|c| c.lock == lock));
    let locks: Vec<_> = (0..3)
        .map(|i| {
            members[i].lock_lattice_pool_checked(&checked[i], 0, &committee.vk_digest, |stmt| roster_devs[i].raw(stmt, COMMITTEE_CTX)).unwrap()
        })
        .collect();
    // Two locks are not a certificate, and a certificate is for one lock.
    assert!(PoolLockCertificate::collect(&scheme, &roster_pks, 0, lock.turn, lock.digest(), &locks[..2]).is_err());
    let cert = PoolLockCertificate::collect(&scheme, &roster_pks, 0, lock.turn, lock.digest(), &locks).unwrap();
    let other = PoolLockCertificate { lock_digest: [0; 50], ..cert.clone() };
    assert!(members[3].share_lattice_checked(checked[3].clone(), &scheme, &roster_pks, 0, &other, &mut signers[3]).is_err());
    let mut combiner = Combiner::new(&scheme, lock.clone(), ready.payload.clone(), &st.limits).unwrap();
    for i in [0usize, 1, 3] {
        combiner.add(members[i].share_lattice_checked(checked[i].clone(), &scheme, &roster_pks, 0, &cert, &mut signers[i]).unwrap()).unwrap();
    }
    let voucher = combiner.combine().unwrap();
    assert_eq!(voucher.signature.encode().unwrap().len(), 9_256);
    let message = voucher.payload.signing_bytes(&st.limits).unwrap();
    assert!(verify_lattice_signature(&committee.vk, &message, &voucher.signature));
    assert_eq!(members[3].state().commitment(), lock.after);
}
