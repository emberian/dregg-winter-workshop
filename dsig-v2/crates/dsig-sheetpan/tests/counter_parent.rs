//! Check the recursive parent-control equation on a saved counter.
use dsig_binfield::BinExt;
use dsig_sheetpan::circuit_layout::{CTRL_NZ_BIT, SW_CTRL_LANE};
use dsig_sheetpan::structured::RowBinExtRegion;
use dsig_sheetpan::{
    BushelReceipt, ReceiptChainParams, ReceiptChainTip, SheetpanStepProof, StepStmt, StepVk,
    execute_receipt_batch, prove_sheetpan_step_from_witness, synthesize_step_witness,
    verify_sheetpan_step,
};
#[test]
#[ignore = "full recursive witness regression"]
fn counter_parent_control_is_checked_in_the_proof() {
    let vk = StepVk::build();
    let bytes =
        std::fs::read(std::env::var_os("DWW_COUNTER_PARENT").expect("DWW_COUNTER_PARENT")).unwrap();
    let pi_0 = SheetpanStepProof::from_bytes(&bytes[328..]).unwrap();
    let mut nf = [0u8; 50];
    for (i, v) in [0u64, 17, 23, 41].into_iter().enumerate() {
        nf[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    let params = ReceiptChainParams {
        asset_id: u64::from_le_bytes(*b"FPCTR001"),
        anchor_era: 0,
        nullifier_floor: nf,
    };
    let g_tip = params.genesis_tip();
    let mut opening = [0; 40];
    for (w, bs) in opening.iter_mut().zip(bytes[8..328].chunks_exact(8)) {
        *w = u64::from_le_bytes(bs.try_into().unwrap());
    }
    let mut last = nf;
    last[..8].copy_from_slice(&64u64.to_le_bytes());
    let tip_c0 = ReceiptChainTip {
        state: dsig_sheetpan::ReceiptChainState {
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
    let honest_words_1 =
        synthesize_step_witness(&vk, &statement, &g_tip, &tip_c0, &txs_1, Some(&parent_0))
            .expect("honest h=1 witness");

    {
        let mut w_bad_nz = honest_words_1.clone();
        let sw_base = vk.layout.word_range(vk.segs.words).start;
        w_bad_nz[sw_base + SW_CTRL_LANE * 32 + CTRL_NZ_BIT] = 0;
        let am = &mut w_bad_nz[vk.layout.word_range(vk.segs.alg_main)];
        RowBinExtRegion::write_slot(
            am,
            3,
            vk.slots.nz_bit_lane,
            vk.slots.nz_bit_slot,
            BinExt::ZERO,
        );

        let forged = prove_sheetpan_step_from_witness(&vk, &statement, w_bad_nz, [0x41; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "H1 falsifier: verifier MUST reject forged nz_bit=0 at h=1"
        );
    }
}
