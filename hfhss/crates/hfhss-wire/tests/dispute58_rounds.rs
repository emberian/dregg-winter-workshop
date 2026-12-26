// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise every step choice at each geometry boundary with authenticated Case A openings.
use hfhss_wire::col_dispute::dispute58::{host::*, *};
use std::fmt::Write;
use std::process::Command;

fn word(st: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(st[at..at + 8].try_into().unwrap())
}

// Reconstruct the current interval from the account. Fine rounds still keep TARGET_VAL
// for the whole coarse posting, so the active endpoints come from the picked pair.
fn record(row: &mut String, st: &[u8]) {
    let n = u32::from_le_bytes(
        st[off::TOTAL_STEPS..off::TOTAL_STEPS + 4]
            .try_into()
            .unwrap(),
    );
    let lvl = st[off::COARSE_LEVEL];
    let status = check_state_magic(st).unwrap();
    let (count, lo, hi, a, b) = match status {
        Dispute58Status::WaitingWorkerCoarse | Dispute58Status::WaitingPickChunk => {
            let lo = st[off::SUPER_CHUNK] as usize * SUPER_CHUNK_STEPS;
            let hi = if lvl == 1 {
                n as usize
            } else {
                (lo + SUPER_CHUNK_STEPS).min(n as usize)
            };
            (
                st[off::COARSE_COUNT],
                lo,
                hi,
                off::COARSE_SUMS,
                off::TARGET_VAL,
            )
        }
        Dispute58Status::WaitingWorkerFine | Dispute58Status::FinePosted => {
            let lo = global_picked_chunk(st) * FINE_STEPS;
            let k = st[off::FINE_COUNT];
            let a = off::COARSE_SUMS + 8 * (global_picked_chunk(st) % MAX_COARSE_CHUNKS);
            (k, lo, lo + k as usize, a, a + 8)
        }
        _ => panic!("not a live court: {status:?}"),
    };
    write!(
        row,
        " {}/{lvl}/{count}/{lo}/{hi}/{}/{}",
        status as u8,
        word(st, a),
        word(st, b)
    )
    .unwrap();
}

fn opened(n: usize, target: u64, h: &MerkleTree58, k: &MerkleTree58) -> Vec<u8> {
    let mat = MerkleTree58::build(
        DOM_HMAT_NODE,
        (0..128)
            .map(|j| hash_hmat_leaf(sha256v, j, &h.root()))
            .collect(),
    );
    let b = build_b58_tree(&[target; 128]).unwrap();
    let y = build_y58_tree(&[0; 128]).unwrap();
    let params = OpenDisputeParams {
        bump: 1,
        scale_mode: ScaleMode::ColMaxNorm7Int,
        scale_shift_s: 0,
        receipt_digest: [1; 32],
        worker: [2; 32],
        challenger: [3; 32],
        source_record: [4; 32],
        w_matrix_root: [5; 32],
        h_matrix_root: mat.root(),
        query_root: [6; 32],
        ksk_root: hash_krow_leaf(sha256v, 0, &k.root()),
        y_root: y.root(),
        b_star_root: b.root(),
        m_rows: 1,
        dim_k: 128,
        dim_n: 128,
        case_a_len: (n * SUB_CHUNK) as u32,
    };
    let mut st = vec![0; DISPUTE58_STATE_LEN];
    init_dispute_state(&mut st, &params, None, 0).unwrap();
    let mut open = vec![0; 8]; // row and column zero
    open.extend(target.to_le_bytes());
    open.extend(b.prove_bytes(0));
    apply_open_b_star(sha256v, &mut st, &open, 1).unwrap();
    let mut open_y = vec![0; 8];
    open_y.extend(y.prove_bytes(0));
    apply_worker_open_y(sha256v, &mut st, &open_y, 2).unwrap();
    let mut select = vec![CaseKind::CaseAPacking as u8];
    select.extend(h.root());
    select.extend(k.root());
    select.extend(mat.prove_bytes(0));
    apply_select_case(sha256v, &mut st, &select, 3).unwrap();
    st
}

#[test]
#[ignore = "requires the dispute58-rounds Lake executable"]
fn clipped_rounds_match_lean() {
    let exe =
        std::env::var_os("DISPUTE58_ROUNDS").expect("set DISPUTE58_ROUNDS to the Lake binary");
    let out = Command::new(exe).output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lean = text.lines();
    assert!(valid_dispute58_dims(1, 128, 128, MAX_CASE_A_LEN as u32));
    assert!(!valid_dispute58_dims(
        1,
        128,
        128,
        (MAX_CASE_A_LEN + SUB_CHUNK) as u32
    ));
    for n in [31, 32, 33, 2048, 2049, 2081] {
        let mut h_col = vec![0; n * SUB_CHUNK];
        let dots: Vec<_> = (0..n).map(|i| Q_STREAM - (i as u64 + 1)).collect();
        for (chunk, dot) in h_col.chunks_exact_mut(SUB_CHUNK).zip(&dots) {
            chunk[0] = *dot;
        }
        let (h, hc) = build_h_col_tree(&h_col).unwrap();
        let (_, ks, kc) = build_ksk58_tree(&[vec![1; n * SUB_CHUNK]]).unwrap();
        let (prefix, _) = build_prefix_coarse_q58(&dots);
        let good = opened(n, prefix[n], &h, &ks[0]);
        let bad = opened(n, addq58(prefix[n], 1), &h, &ks[0]);
        for mode in [
            FaultKind::WorkerTimeoutCoarse,
            FaultKind::WorkerTimeoutFine,
            FaultKind::BoundaryFault,
            FaultKind::ContinuityFault,
            FaultKind::ChallengerTimeoutPick,
            FaultKind::ChallengerTimeoutStep,
        ] {
            let mut st = good.clone();
            let mut row = format!("{n} fault {}", mode as u8);
            record(&mut row, &st);
            loop {
                let level = st[off::COARSE_LEVEL];
                if level == 0 && mode == FaultKind::WorkerTimeoutCoarse {
                    break;
                }
                let (_, mut v) = build_prefix_coarse_window_q58(&dots, level, st[off::SUPER_CHUNK]);
                let last = v.len() - 1;
                if level == 0 && mode == FaultKind::BoundaryFault {
                    v[last] = addq58(v[last], 1);
                }
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&v), 4).unwrap();
                if st[off::STATUS] == Dispute58Status::SlashWorker as u8 {
                    break;
                }
                record(&mut row, &st);
                if level == 0 && mode == FaultKind::ChallengerTimeoutPick {
                    break;
                }
                apply_challenger_pick_chunk(&mut st, &(last as u32).to_le_bytes(), 4).unwrap();
                record(&mut row, &st);
                if level == 0 {
                    if mode != FaultKind::WorkerTimeoutFine {
                        let mut v = extract_fine_slice_q58(&prefix, n, global_picked_chunk(&st));
                        if mode == FaultKind::ContinuityFault {
                            let end = v.last_mut().unwrap();
                            *end = addq58(*end, 1);
                        }
                        apply_worker_post_fine(&mut st, &encode_u64_le_vec(&v), 5).unwrap();
                        if st[off::STATUS] == Dispute58Status::FinePosted as u8 {
                            record(&mut row, &st);
                        }
                    }
                    break;
                }
            }
            if st[off::STATUS] != Dispute58Status::SlashWorker as u8 {
                let deadline = word(&st, off::DEADLINE_SLOT);
                apply_claim_timeout(&mut st, deadline + 1).unwrap();
            }
            assert_eq!(st[off::FAULT_KIND], mode as u8);
            write!(row, " {}", st[off::STATUS]).unwrap();
            assert_eq!(lean.next(), Some(row.as_str()));
        }
        for j in 0..n {
            for fraud in [false, true] {
                let mut row = format!("{n} {j} {fraud}");
                let mut worker = dots.clone();
                let mut st = if fraud {
                    worker[j] = addq58(worker[j], 1);
                    bad.clone()
                } else {
                    good.clone()
                };
                record(&mut row, &st);
                while st[off::STATUS] == Dispute58Status::WaitingWorkerCoarse as u8 {
                    let (level, sup) = (st[off::COARSE_LEVEL], st[off::SUPER_CHUNK]);
                    let (_, actual) = build_prefix_coarse_window_q58(&dots, level, sup);
                    let (_, posted) = build_prefix_coarse_window_q58(&worker, level, sup);
                    apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&posted), 4).unwrap();
                    record(&mut row, &st);
                    let sums = read_onchain_coarse_sums(&st).unwrap();
                    let pick = if fraud {
                        find_first_bad_coarse_chunk(&sums, &actual).unwrap()
                    } else if level == 1 {
                        j / SUPER_CHUNK_STEPS
                    } else {
                        (j / FINE_STEPS) % MAX_COARSE_CHUNKS
                    };
                    let before = st.clone();
                    let invalid = (sums.len() as u32).to_le_bytes();
                    assert_eq!(
                        apply_challenger_pick_chunk(&mut st, &invalid, 4),
                        Err(Dispute58Error::InvalidChunkIndex)
                    );
                    assert_eq!(st, before);
                    let mut idle = st.clone();
                    let deadline = word(&st, off::DEADLINE_SLOT);
                    apply_claim_timeout(&mut idle, deadline + 1).unwrap();
                    assert_eq!(
                        idle[off::FAULT_KIND],
                        FaultKind::ChallengerTimeoutPick as u8
                    );
                    apply_challenger_pick_chunk(&mut st, &(pick as u32).to_le_bytes(), 4).unwrap();
                    record(&mut row, &st);
                }

                let chunk = global_picked_chunk(&st);
                let (claimed, _) = build_prefix_coarse_q58(&worker);
                let fine = extract_fine_slice_q58(&claimed, n, chunk);
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&fine), 5).unwrap();
                record(&mut row, &st);
                let posted = read_onchain_fine_sums(&st).unwrap();
                let actual = extract_fine_slice_q58(&prefix, n, chunk);
                let local = if fraud {
                    find_first_bad_fine_step(&posted, &actual).unwrap()
                } else {
                    j % FINE_STEPS
                };
                assert_eq!(chunk * FINE_STEPS + local, j);
                let mut args = vec![local as u8];
                args.extend(hc[j]);
                args.extend(kc[0][j]);
                args.extend(h.prove_bytes(j));
                args.extend(ks[0].prove_bytes(j));
                let before = st.clone();
                args[0] = st[off::FINE_COUNT];
                assert_eq!(
                    apply_resolve_case_a_step(sha256v, &mut st, &args, 6),
                    Err(Dispute58Error::InvalidDimensions)
                );
                assert_eq!(st, before);
                args[0] = local as u8;
                let decision = apply_resolve_case_a_step(sha256v, &mut st, &args, 6);
                if fraud {
                    decision.unwrap();
                    assert_eq!(st[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
                } else {
                    assert_eq!(decision, Err(Dispute58Error::StepMatchesHonest));
                    assert_eq!(st, before);
                    let at = off::FINE_SUMS + 8 * local;
                    write!(
                        row,
                        " {}/0/1/{j}/{}/{}/{}",
                        st[off::STATUS],
                        j + 1,
                        word(&st, at),
                        word(&st, at + 8)
                    )
                    .unwrap();
                    let deadline = word(&st, off::DEADLINE_SLOT);
                    assert_eq!(
                        apply_claim_timeout(&mut st, deadline),
                        Err(Dispute58Error::DeadlineNotExpired)
                    );
                    assert_eq!(st, before);
                    apply_claim_timeout(&mut st, deadline + 1).unwrap();
                    assert_eq!(st[off::FAULT_KIND], FaultKind::ChallengerTimeoutStep as u8);
                }
                write!(row, " {}", st[off::STATUS]).unwrap();
                assert_eq!(lean.next(), Some(row.as_str()));
            }
        }
    }
    assert_eq!(lean.next(), None);
}
