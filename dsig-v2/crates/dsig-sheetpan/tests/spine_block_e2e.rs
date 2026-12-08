//! End-to-end Spine blocks (`dsig_sheetpan::block`) over the real recursive step
//! (`bit_vars = 28`): two blocks proved from genesis, the second step verifying the first, each
//! with its nullifier-tree block proof and seal, verified one at a time and as a chain.

use dsig_binfield::BinTarget;
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_sheetpan::sorted_gap_nft::SortedGapTree;
use dsig_sheetpan::{
    BlockError, ReceiptChainParams, SEAL_LANE, SheetpanSpineBlock, SpineParams, SpineTip, StepVk,
    prove_sheetpan_block, spine_genesis_tip, verify_sheetpan_block, verify_sheetpan_chain,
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
    let tip0 = SpineTip::genesis(&params.genesis);

    let (b0, tip1) =
        prove_sheetpan_block(&vk, &params, &tip0, None, &mut tree, &[], [0x10; 32], &mut rng).expect("block 0");
    let (b1, tip2) = prove_sheetpan_block(&vk, &params, &tip1, Some(&b0.step), &mut tree, &[], [0x11; 32], &mut rng)
        .expect("block 1");

    assert_eq!(verify_sheetpan_block(&vk, &params, &tip0, &b0), Ok(tip1));
    assert_eq!(verify_sheetpan_block(&vk, &params, &tip1, &b1), Ok(tip2));
    assert_eq!(verify_sheetpan_chain(&vk, &params, &[b0.clone(), b1.clone()]), Ok(tip2));
    // The root the recursive tip is about opens to the tree state after both blocks.
    assert_eq!((tip2.blocks, tip2.nft_state()), (2, tree.state_digest()));
    assert_eq!(b1.step.stmt.current_state, tip2.tip.state.root_bytes());

    // Blocks out of order, a step paired with another block's body, and a body edited after
    // its step was proved are all refused.
    assert!(verify_sheetpan_chain(&vk, &params, &[b1.clone(), b0.clone()]).is_err());
    let mixed = SheetpanSpineBlock { step: b1.step.clone(), body: b0.body.clone() };
    assert!(matches!(verify_sheetpan_block(&vk, &params, &tip0, &mixed), Err(BlockError::Statement(_))));
    let mut resealed = b0.clone();
    resealed.body.receipts[SEAL_LANE].post_commit[0] ^= 1;
    assert!(verify_sheetpan_block(&vk, &params, &tip0, &resealed).is_err());
    let mut refilled = b0;
    refilled.body.receipts[3].instance_id = 1;
    assert!(verify_sheetpan_block(&vk, &params, &tip0, &refilled).is_err());
}
