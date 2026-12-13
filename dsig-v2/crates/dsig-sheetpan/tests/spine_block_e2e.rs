//! End-to-end Spine blocks (`dsig_sheetpan::block`) over the real recursive step
//! (`bit_vars = 28`): two blocks proved from genesis, the second step verifying the first, each
//! with its nullifier-tree block proof and seal, verified one at a time and as a chain.

use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_sheetpan::sorted_gap_nft::SortedGapTree;
use dsig_sheetpan::{
    BlockError, ReceiptChainParams, SEAL_LANE, SheetpanSpineBlock, SpineParams, StepVk, VerifiedBlockBundle,
    export_sheetpan_akita_tip, prove_sheetpan_block, spine_genesis_tip, verify_sheetpan_block, verify_sheetpan_chain,
};
use dsig_slab::zk::ZkPcsMode;

const NFT_DEPTH: usize = 10;
const CHAIN: ReceiptChainParams = ReceiptChainParams { asset_id: 0xA55E7, anchor_era: 77, nullifier_floor: [0u8; 50] };

#[test]
fn two_spine_blocks_verify_from_genesis_and_cannot_be_recombined() {
    let vk = StepVk::build();
    let mut tree = SortedGapTree::new(NFT_DEPTH).unwrap();
    let params = SpineParams {
        genesis: spine_genesis_tip(&CHAIN, &tree.state_digest(), NFT_DEPTH),
        nft_target: BinTarget::Classical128,
        inner_profile: BinZkProfile::default(),
        inner_mode: ZkPcsMode::default(),
        circuits: &[],
    };
    let mut rng = XofRng::from_seed([7; 32]);
    let v0 = VerifiedBlockBundle::genesis(&params).unwrap();

    let (b0, tip1) =
        prove_sheetpan_block(&vk, &params, &v0, None, &mut tree, &[], [0x10; 32], &mut rng).expect("block 0");
    // Step sealing happens only over a verified chain: block 1 recurses over block 0's step only
    // once block 0 (its object proofs, tree insertion and seal) verified.
    let v1 = verify_sheetpan_block(&vk, &params, &v0, &b0).unwrap();
    assert_eq!(v1.tip(), &tip1);
    assert!(matches!(
        prove_sheetpan_block(&vk, &params, &v1, None, &mut tree.clone(), &[], [0x11; 32], &mut rng),
        Err(BlockError::Statement(_))
    ));
    let (b1, tip2) = prove_sheetpan_block(&vk, &params, &v1, Some(&b0.step), &mut tree, &[], [0x11; 32], &mut rng)
        .expect("block 1");
    // A parent step other than the one the bundle verified is refused.
    assert!(matches!(
        prove_sheetpan_block(&vk, &params, &v1, Some(&b1.step), &mut tree.clone(), &[], [0x12; 32], &mut rng),
        Err(BlockError::Statement(_))
    ));

    let v2 = verify_sheetpan_block(&vk, &params, &v1, &b1).unwrap();
    assert_eq!(v2.tip(), &tip2);
    assert_eq!(verify_sheetpan_chain(&vk, &params, &[b0.clone(), b1.clone()]), Ok(v2.clone()));
    // The root the recursive tip is about opens to the tree state after both blocks.
    assert_eq!((v2.blocks(), v2.tip().nft_state()), (2, tree.state_digest()));
    assert_eq!(b1.step.stmt.current_state, v2.tip().tip.state.root_bytes());
    // The exported header is the verified one, bound to the chain of every verified block.
    let header = v2.header();
    assert_eq!((header.stmt.as_ref(), header.blocks, header.binding), (Some(&b1.step.stmt), 2, *v2.binding()));
    assert_ne!(v1.binding(), v2.binding());
    assert_eq!(v2.admitted_vk_root(), &params.admitted_vk_root());

    // A bundle of another admitted circuit set does not extend this chain.
    let other_circuit = dsig_sheetpan::receipt_slot_circuit().unwrap();
    let other_circuits = [&other_circuit];
    let other = SpineParams { circuits: &other_circuits, ..params };
    assert!(matches!(verify_sheetpan_block(&vk, &other, &v1, &b1), Err(BlockError::Tip(_))));

    // Blocks out of order, a step paired with another block's body, a block with empty/mutated
    // step canopies (C-07), and a body edited after its step was proved are all refused.
    assert!(verify_sheetpan_chain(&vk, &params, &[b1.clone(), b0.clone()]).is_err());
    let mut empty_canopy_blk = b0.clone();
    empty_canopy_blk.step.canopies = [Vec::new(), Vec::new()];
    assert!(matches!(verify_sheetpan_block(&vk, &params, &v0, &empty_canopy_blk), Err(BlockError::Step(_))));
    let mut mutated_canopy0_blk = b0.clone();
    mutated_canopy0_blk.step.canopies[0][0][0] ^= 1;
    assert!(matches!(verify_sheetpan_block(&vk, &params, &v0, &mutated_canopy0_blk), Err(BlockError::Step(_))));
    let mut mutated_canopy1_blk = b0.clone();
    mutated_canopy1_blk.step.canopies[1][0][0] ^= 1;
    assert!(matches!(verify_sheetpan_block(&vk, &params, &v0, &mutated_canopy1_blk), Err(BlockError::Step(_))));
    let mixed = SheetpanSpineBlock { step: b1.step.clone(), body: b0.body.clone() };
    assert!(matches!(verify_sheetpan_block(&vk, &params, &v0, &mixed), Err(BlockError::Statement(_))));
    let mut resealed = b0.clone();
    resealed.body.receipts[SEAL_LANE].post_commit[0] ^= 1;
    assert!(verify_sheetpan_block(&vk, &params, &v0, &resealed).is_err());
    let mut refilled = b0.clone();
    refilled.body.receipts[3].instance_id = 1;
    assert!(verify_sheetpan_block(&vk, &params, &v0, &refilled).is_err());

    // The compressed tip is exported only over a verified chain and a verified body, and the
    // chain it reaches is the one the full step reaches.
    let (akita, va) = export_sheetpan_akita_tip(&vk, &params, &v1, Some(&b0.step), &b1.body, [0x22; 32]).unwrap();
    assert_eq!((&akita.stmt, va.tip()), (&b1.step.stmt, v2.tip()));
    assert!(export_sheetpan_akita_tip(&vk, &params, &v1, Some(&b0.step), &refilled.body, [0x23; 32]).is_err());
    assert!(matches!(
        export_sheetpan_akita_tip(&vk, &params, &v1, None, &b1.body, [0x24; 32]),
        Err(BlockError::Statement(_))
    ));
}
