//! Deterministic scheduler timing and strict RPC method scripts. Every packet
//! still has its own confirmation, even in the no-delay best case.
use super::*;
use std::num::NonZeroUsize;

fn blockhash(tag: u8) -> Reply {
    (
        "getLatestBlockhash",
        json!({"value":{"blockhash":Hash::new_from_array([tag;32]).to_string(),"lastValidBlockHeight":250}}),
    )
}

#[test]
fn consecutive_uploads_share_plan_genesis_and_hash_but_read_a_fresh_bank() {
    let (job, pool, vk) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sponsor");
    SponsorBook::create(&path, payer.pubkey(), 2_000_000).unwrap();

    // The first packet's payload size depends on the resize instructions.
    // Derive it from the real D12 plan instead of fixing an MTU guess.
    let r = job.route;
    let (payload, _) = pool5_payword_d12_vk();
    let tail = VkView::parse(payload)
        .unwrap()
        .wprg
        .scratch_tail_bytes_for_tier(job.tier);
    let root = job.statement().unwrap().1;
    let packets = zk_stage_packets_v1(
        &r.verifier.into(),
        &payer.pubkey(),
        &r.vk.into(),
        &[0; 32],
        &root,
        job.tier,
        &job.proof,
        tail,
        1,
    )
    .unwrap();
    let written: u32 = packets[0]
        .iter()
        .filter(|ix| ix.data[0] == OP_WRITE_STAGE)
        .map(|ix| (ix.data.len() - 5) as u32)
        .sum();
    let mut stage = vec![0; STAGE_STATE_OFF];
    stage[..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(payer.pubkey().as_ref());
    stage[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(&r.vk);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&sbf_key_digest());
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&root);
    stage[STAGE_TIER] = job.tier;
    stage[STAGE_PHASE] = PHASE_WRITING;
    stage[STAGE_WRITTEN..STAGE_WRITTEN + 4].copy_from_slice(&written.to_le_bytes());
    let confirmed =
        |slot: u64| status(json!({"slot":slot,"confirmationStatus":"confirmed","err":null}));
    let (mut rpc, server) = mock(vec![
        genesis(),
        bank(50, json!([null, pool, null])),
        bank(50, json!([vk])),
        blockhash(1),
        ("sendTransaction", json!("echo")),
        status(Value::Null), // a fast first probe must not trigger a duplicate send
        confirmed(51),
        bank(52, json!([account(r.verifier, &stage), pool, null])),
        ("sendTransaction", json!("echo")),
        confirmed(53),
    ]);
    let mut sleeps = Vec::new();
    let mut polls = 0;
    let progress = Session::run(
        NonZeroUsize::new(5).unwrap(),
        |session| {
            let p = job.drive_in(&mut rpc, &payer, &path, false, session)?;
            assert_eq!(
                session
                    .plan(|| panic!("expected a cached plan"))
                    .unwrap()
                    .len(),
                packets.len()
            );
            Ok(p)
        },
        |_| polls += 1,
        |delay| sleeps.push(delay),
    )
    .unwrap();
    assert_eq!(progress, Progress::Advanced(2));
    assert_eq!(polls, 5);
    assert_eq!(sleeps, [Duration::from_millis(100)]);
    let calls = server.join().unwrap();
    assert_eq!(calls[5], calls[6]);
    assert_eq!(calls[7][1]["minContextSlot"], 51);
    assert_ne!(calls[4][0], calls[8][0]);
    assert_ne!(calls[6][0], calls[9][0]);
}

#[test]
fn fast_confirmations_require_no_sleep_even_across_a_full_d12_run() {
    // Historical D12 split-terminal plan, 69 uploads + 89 cranks + 1 consume.
    const PACKETS: usize = 159;
    let mut polls = 0;
    let progress = Session::run(
        NonZeroUsize::new(2 * PACKETS).unwrap(),
        |_| {
            polls += 1;
            Ok(if polls % 2 == 1 {
                Progress::Pending(format!("tx{polls}"))
            } else if polls == 2 * PACKETS {
                Progress::Confirmed {
                    signature: "receipt".into(),
                    slot: 159,
                }
            } else {
                Progress::Advanced(polls / 2)
            })
        },
        |_| (),
        |_| panic!("immediate confirmations should never sleep"),
    )
    .unwrap();
    assert_eq!(polls, 2 * PACKETS);
    assert!(matches!(progress, Progress::Confirmed { .. }));
}

#[test]
fn slow_status_backs_off_without_sleeping_past_the_poll_budget() {
    let mut sleeps = Vec::new();
    let mut retries = Vec::new();
    let result = Session::run(
        NonZeroUsize::new(7).unwrap(),
        |session| {
            retries.push(session.can_retry());
            Ok(Progress::Pending("sig".into()))
        },
        |_| (),
        |delay| sleeps.push(delay.as_millis()),
    )
    .unwrap();
    assert_eq!(sleeps, [100, 100, 200, 400, 800]);
    assert_eq!(retries, [true, false, false, false, false, true, true]);
    assert_eq!(result, Progress::Pending("sig".into()));
}

#[test]
fn blockhash_reuse_requires_advancing_uploads_within_eight_slots() {
    let (rpc, server) = mock((1..=6).map(blockhash).collect());
    let mut session = Session::default();
    for (slot, offset, tag) in [
        (20, Some(0), 1),
        (27, Some(900), 1),
        (28, Some(1800), 2), // eighth slot, irrespective of last use
        (28, Some(1800), 3), // a repeated offset
        (29, Some(900), 4),  // a rollback
        (30, None, 5),       // cranks may have identical instruction bytes
        (31, None, 6),
    ] {
        let result = session.blockhash(&rpc, slot, offset).unwrap();
        assert_eq!(result, (Hash::new_from_array([tag; 32]), 250));
    }
    let calls = server.join().unwrap();
    assert_eq!(calls[1][0]["minContextSlot"], 28);
}

#[test]
fn compact_d12_driver_resumes_writes_and_finishes_from_only_the_header() {
    use dsig_solana_wire::pcs::BaseFoldParams;
    use dsig_solana_wire::slab::{STEP_INNER_TREES, STEP_WPRG_WEIGHTS};
    // Transport-only proof. The corresponding signed LiteSVM test exercises
    // the actual prover, all ledger transitions and the negative consumer.
    let (mut job, _, _) = fixture();
    job.proof.resize(263_818, 7);
    job.proof[6] = 14;
    job.proof[8] = 0;
    let payer = Keypair::new();
    let writer = payer.pubkey();
    let salt = Session::salt(&job, writer).unwrap();
    let r = job.route;
    let verifier = Address::from(r.verifier);
    let stage = zk_stage_pda(&verifier, &writer, &salt);
    let (args, root) = job.statement().unwrap();
    let consumer = ix_settle_or_refund_pool5_payword(
        &r.program.into(),
        &writer,
        &verifier,
        &stage,
        &r.pool_id,
        &r.recipient.into(),
        &args,
        None,
    );
    let packet = |session: &mut Session, h: Option<&[u8]>| {
        session.packet(&job, writer, salt, stage, root, h, consumer.clone())
    };

    let (kind, prelude) = packet(&mut Session::default(), None).unwrap();
    assert!(kind == Kind::Upload);
    assert_eq!(prelude[0].data[0], OP_INIT_STAGE);
    assert_eq!(prelude[0].data.last(), Some(&COMPACT_SHARED));
    let first: usize = prelude
        .iter()
        .filter(|ix| ix.data[0] == OP_WRITE_STAGE)
        .map(|ix| ix.data.len() - 5)
        .sum();

    let mut h = [0u8; STAGE_STATE_OFF];
    h[..8].copy_from_slice(STAGE_MAGIC);
    h[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(writer.as_ref());
    h[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(&r.vk);
    h[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&sbf_key_digest());
    h[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&root);
    h[STAGE_TIER] = job.tier;
    h[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&1u16.to_le_bytes());
    h[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(job.proof.len() as u32).to_le_bytes());
    let tail = compact_tail_len(&VkView::parse(&pool5_payword_d12_vk().0).unwrap());
    h[STAGE_TAIL_LEN..STAGE_LAYOUT].copy_from_slice(&tail.to_le_bytes()[..3]);
    h[STAGE_LAYOUT] = COMPACT_SHARED;
    h[STAGE_PHASE] = PHASE_WRITING;
    h[STAGE_WRITTEN..STAGE_ROW_CURSOR].copy_from_slice(&(first as u32).to_le_bytes());
    let (_, next) = packet(&mut Session::default(), Some(&h)).unwrap();
    assert_eq!(write_offset(&next), Some(first as u32));
    h[STAGE_TAIL_LEN] ^= 1;
    assert!(packet(&mut Session::default(), Some(&h)).is_err());
    h[STAGE_TAIL_LEN] ^= 1;

    h[STAGE_PHASE] = PHASE_VERIFYING;
    h[STAGE_CRANK_STEP] = STEP_WPRG_WEIGHTS;
    h[STAGE_WRITTEN..STAGE_ROW_CURSOR].copy_from_slice(&(STAGE_COMPACT_HEAD as u32).to_le_bytes());
    h[STAGE_ROW_CURSOR..STAGE_ROW_CURSOR + 4].copy_from_slice(&260u32.to_le_bytes());
    let (kind, paired) = packet(&mut Session::default(), Some(&h)).unwrap();
    assert!(kind == Kind::Upload);
    assert_eq!(write_offset(&paired), Some(STAGE_COMPACT_HEAD as u32));
    assert_eq!(paired.len(), 2);
    assert_eq!(paired[1].data[0], OP_VERIFY_CRANK);

    h[STAGE_CRANK_STEP] = STEP_INNER_TREES;
    h[STAGE_TREE_CURSOR] = BaseFoldParams::everyday80(14).unwrap().num_trees as u8 - 1;
    assert!(packet(&mut Session::default(), Some(&h)).is_err());
    h[STAGE_WRITTEN..STAGE_ROW_CURSOR].copy_from_slice(&(job.proof.len() as u32).to_le_bytes());
    let (kind, fused) = packet(&mut Session::default(), Some(&h)).unwrap();
    assert!(kind == Kind::Consume);
    assert_eq!(fused.len(), 2);
    assert_eq!(fused[0].data[0], OP_VERIFY_CRANK);
    assert_eq!(fused[1], consumer);
    for ixs in [&prelude, &next, &paired, &fused] {
        let tx = build_zk_tx_v1(ixs, &writer, &[&payer], Hash::default(), Some(1_400_000)).unwrap();
        assert!(wincode::serialize(&tx).unwrap().len() <= 4096);
        assert_eq!(tx.verify_with_results(), vec![true]);
    }
}

#[test]
fn learns_a_repeated_confirmation_delay_and_recovers_when_the_bank_speeds_up() {
    use std::cell::Cell;
    let since_send = Cell::new(0u128);
    let mut waits = Vec::new();
    let mut probes = Vec::new();
    let mut pending = false;
    let progress = Session::run(
        NonZeroUsize::new(100).unwrap(),
        |_| {
            let packet = waits.len();
            if packet == 8 {
                return Ok(Progress::Closed);
            }
            let sig = format!("tx{packet}");
            if !pending {
                pending = true;
                since_send.set(0);
                probes.push(0);
                return Ok(Progress::Pending(sig));
            }
            probes[packet] += 1;
            let target = if packet < 4 { 400 } else { 0 };
            if since_send.get() < target {
                return Ok(Progress::Pending(sig));
            }
            waits.push(since_send.get());
            pending = false;
            Ok(Progress::Advanced(packet + 1))
        },
        |_| (),
        |wait| since_send.set(since_send.get() + wait.as_millis()),
    )
    .unwrap();
    assert_eq!(progress, Progress::Closed);
    assert_eq!(probes, [4, 3, 2, 2, 1, 1, 1, 1]);
    assert_eq!(waits, [400, 400, 400, 400, 300, 150, 75, 0]);
}

#[test]
fn wall_budget_includes_step_latency_and_clips_requested_sleeps() {
    use std::cell::Cell;
    let elapsed = Cell::new(0u64);
    let mut retries = Vec::new();
    let mut waits = Vec::new();
    let result = Session::run_until(
        NonZeroUsize::new(20).unwrap(),
        |s| {
            retries.push(s.can_retry());
            // Simulated synchronous bank/status cost, independent of the
            // conservative requested-sleep basis of retry authorization.
            elapsed.set(elapsed.get() + 420);
            Ok(Progress::Pending("packet".into()))
        },
        |_| (),
        |d| {
            let ms = d.as_millis() as u64;
            waits.push(ms);
            elapsed.set(elapsed.get() + ms);
        },
        || Some(Duration::from_millis(900u64.saturating_sub(elapsed.get()))),
    )
    .unwrap();
    assert_eq!(result, Progress::Deadline);
    assert_eq!(retries, [true, false]);
    assert_eq!(waits, [60]);
    assert_eq!(elapsed.get(), 900);
}

#[test]
fn duplicate_crank_waits_for_rotation_without_a_pending_charge() {
    let (job, pool, _) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    SponsorBook::create(&path, payer.pubkey(), 2_000_000).unwrap();
    let mut stage = vec![0; STAGE_STATE_OFF];
    stage[..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(payer.pubkey().as_ref());
    stage[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(&job.route.vk);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&sbf_key_digest());
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&job.statement().unwrap().1);
    stage[STAGE_TIER] = job.tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    let header = || bank(51, json!([account(job.route.verifier, &stage), pool, null]));
    let confirmed = || status(json!({"slot":51,"confirmationStatus":"confirmed","err":null}));
    let (mut rpc, server) = mock(vec![
        genesis(),
        header(),
        blockhash(1),
        ("sendTransaction", json!("echo")),
        confirmed(),
        header(),
        blockhash(1),
        header(),
        blockhash(2),
        ("sendTransaction", json!("echo")),
        confirmed(),
    ]);
    let mut session = Session::default();
    let mut step = || {
        job.drive_in(&mut rpc, &payer, &path, false, &mut session)
            .unwrap()
    };
    let Progress::Pending(first) = step() else {
        panic!("missing first packet")
    };
    assert_eq!(step(), Progress::Advanced(1));
    assert_eq!(step(), Progress::WaitingForBlockhash);
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.committed(), book.unresolved()), (5000, 0));
    let Progress::Pending(second) = step() else {
        panic!("missing second packet")
    };
    assert_ne!(first, second);
    assert_eq!(step(), Progress::Advanced(2));
    assert_eq!(server.join().unwrap().len(), 11);
}
