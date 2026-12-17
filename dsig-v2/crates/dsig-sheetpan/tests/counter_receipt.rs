//! What a receiver of an SCTR0001 counter receipt checks, on a history
//! produced here: two recursive steps from `[0, 17, 23, 41]`, each step
//! proving 64 receipt slots and verifying its predecessor in the parent.
//!
//! `cargo test --locked -j4 -p dsig-sheetpan --test counter_receipt -- --nocapture`
//! with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`: 21.4 s wall and 1.73 GiB peak RSS
//! on this Mac (2026-12-17); each of the three steps proves in about 7 s,
//! receipts are about 528 KB and the receiver verifies in 21 ms.
use dsig_binfield::BinExt;
use dsig_sheetpan::circuit_layout::{CTRL_NZ_BIT, SW_CTRL_LANE};
use dsig_sheetpan::structured::RowBinExtRegion;
use dsig_sheetpan::{
    BushelReceipt, ReceiptChainParams, ReceiptChainState, ReceiptChainTip, SheetpanStepProof,
    StepStmt, StepVk, counter::Counter, execute_receipt_batch, prove_sheetpan_step_from_witness,
    synthesize_step_witness, verify_sheetpan_step,
};
use std::sync::OnceLock;
use std::time::Instant;

const INITIAL: [u64; 4] = [0, 17, 23, 41];
const HEADER: usize = 328;

/// Receipts after one and after two steps, each checked by a separately
/// constructed counter key before the next step extends it.
fn history() -> &'static [Vec<u8>; 2] {
    static HISTORY: OnceLock<[Vec<u8>; 2]> = OnceLock::new();
    HISTORY.get_or_init(|| {
        let producer = Counter::new().unwrap();
        let receiver = Counter::new().unwrap();
        let start = Instant::now();
        let first = producer.append(INITIAL, None, [1; 32]).unwrap();
        eprintln!("step 1 proved in {:?}, {} B", start.elapsed(), first.len());
        let prior = receiver.verify(&first, INITIAL, 1, [1, 17, 23, 41]).unwrap();
        let start = Instant::now();
        let second = producer.append(INITIAL, Some(&prior), [2; 32]).unwrap();
        eprintln!("step 2 proved in {:?}, {} B", start.elapsed(), second.len());
        [first, second]
    })
}

#[test]
fn receiver_accepts_counter_receipt_only_at_its_statement() {
    let bytes = &history()[1];
    let counter = Counter::new().unwrap();
    let last = [2, 17, 23, 41];
    let start = Instant::now();
    let accepted = counter.verify(bytes, INITIAL, 2, last).unwrap();
    eprintln!("receiver verified two steps in {:?}", start.elapsed());
    assert_eq!(accepted.state(), last);
    assert_eq!(accepted.steps(), 2);
    assert_eq!(bytes.len(), HEADER + accepted.proof_bytes());
    assert_eq!(bytes.len(), 24920 + accepted.verifier_proof_bytes());
    for index in 0..4 {
        let mut wrong_initial = INITIAL;
        wrong_initial[index] += 1;
        let mut wrong_last = last;
        wrong_last[index] += 1;
        assert!(counter.verify(bytes, wrong_initial, 2, last).is_err());
        assert!(counter.verify(bytes, INITIAL, 2, wrong_last).is_err());
        assert!(counter.verify(bytes, wrong_initial, 2, wrong_last).is_err());
    }
    for count in [0, 1, 3, Counter::MAX_STEPS + 1] {
        assert!(counter.verify(bytes, INITIAL, count, last).is_err());
    }
    for index in [0, 7, 8, 40, 96, 128, 327, 328, 340, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[index] ^= 1;
        assert!(
            counter.verify(&changed, INITIAL, 2, last).is_err(),
            "word at byte {index}"
        );
    }
    let mut extended = bytes.clone();
    extended.push(0);
    assert!(counter.verify(&extended, INITIAL, 2, last).is_err());
    assert!(
        counter
            .verify(&bytes[..bytes.len() - 1], INITIAL, 2, last)
            .is_err()
    );
    let proof = SheetpanStepProof::from_bytes(&bytes[HEADER..]).unwrap();
    for field in 0..5 {
        let mut changed = proof.clone();
        match field {
            0 => changed.stmt.height += 1,
            1 => changed.stmt.total_txs += 64,
            2 => changed.stmt.step_vk_digest[49] ^= 1,
            3 => changed.stmt.genesis_state[31] ^= 1,
            _ => changed.stmt.current_state[31] ^= 1,
        }
        let wire = [bytes[..HEADER].to_vec(), changed.to_bytes()].concat();
        assert!(counter.verify(&wire, INITIAL, 2, last).is_err());
    }
    // The step-1 receipt is a different statement, not a prefix of this one.
    assert!(counter.verify(&history()[0], INITIAL, 2, last).is_err());
}

/// The parent's nonzero-height control bit is a constraint: a step at
/// height 1 whose witness clears it is proved but not accepted.
#[test]
fn receiver_rejects_step_with_cleared_parent_control() {
    let vk = StepVk::build();
    let bytes = &history()[0];
    let pi_0 = SheetpanStepProof::from_bytes(&bytes[HEADER..]).unwrap();
    let mut nf = [0u8; 50];
    for (i, v) in INITIAL.into_iter().enumerate() {
        nf[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    let params = ReceiptChainParams {
        asset_id: u64::from_le_bytes(*b"FPCTR001"),
        anchor_era: 0,
        nullifier_floor: nf,
    };
    let g_tip = params.genesis_tip();
    let mut opening = [0; 40];
    for (w, bs) in opening.iter_mut().zip(bytes[8..HEADER].chunks_exact(8)) {
        *w = u64::from_le_bytes(bs.try_into().unwrap());
    }
    let mut last = nf;
    last[..8].copy_from_slice(&64u64.to_le_bytes());
    let tip_c0 = ReceiptChainTip {
        state: ReceiptChainState {
            root: dsig_sheetpan::stmt::state_to_words(&pi_0.stmt.current_state),
            last_nullifier: last,
            net: opening[15],
        },
        opening,
    };
    assert!(tip_c0.is_consistent());
    let txs_1 = core::array::from_fn(|i| {
        let mut nullifier = nf;
        nullifier[..8].copy_from_slice(&(65 + i as u64).to_le_bytes());
        BushelReceipt {
            asset_id: params.asset_id,
            nullifier,
            ..BushelReceipt::default()
        }
    });
    let next = execute_receipt_batch(&params, &tip_c0.state, &txs_1).unwrap();
    let statement = StepStmt {
        step_vk_digest: vk.step_vk_digest,
        genesis_state: g_tip.state.root_bytes(),
        current_state: next[63].tip.state.root_bytes(),
        height: 1,
        total_txs: 128,
    };

    let parent_0 = pi_0.to_parent_input();
    let mut words = synthesize_step_witness(&vk, &statement, &g_tip, &tip_c0, &txs_1, Some(&parent_0))
        .expect("height-1 witness");
    let sw_base = vk.layout.word_range(vk.segs.words).start;
    words[sw_base + SW_CTRL_LANE * 32 + CTRL_NZ_BIT] = 0;
    let am = &mut words[vk.layout.word_range(vk.segs.alg_main)];
    RowBinExtRegion::write_slot(am, 3, vk.slots.nz_bit_lane, vk.slots.nz_bit_slot, BinExt::ZERO);

    let start = Instant::now();
    let changed = prove_sheetpan_step_from_witness(&vk, &statement, words, [0x41; 32])
        .expect("a proof of the changed witness is produced");
    eprintln!("changed step proved in {:?}", start.elapsed());
    assert!(
        verify_sheetpan_step(&vk, &changed).is_err(),
        "a height-1 step with a cleared nonzero control bit must not verify"
    );
}
