// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account whose kernel is under a floor, and each of its moves, are read back from the wire as they were written.

use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelLeg, KernelMove, KernelPayout, KernelTerms};
use panzk_zkvm::solana_squared::bounty_hunter::Weights;
use panzk_zkvm::solana_squared::evidence::{Proof, VkDesc};
use panzk_zkvm::solana_squared::slbc_upgrade::{FloorLeg, FloorTerms, withdrawal};
use solana_squared_node::wire::{BinReader, BinWriter, read_claim_proof, read_vk_desc, write_claim_proof, write_vk_desc};

#[test]
fn a_kernel_under_a_floor_goes_over_the_wire() {
    let kernel = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 128, number: 7 };
    let ident = withdrawal(5_000_000);
    let desc = VkDesc::KernelFloor(Box::new(FloorTerms { kernel, ident: ident.clone() }));
    let mut w = BinWriter::new();
    write_vk_desc(&mut w, &desc).unwrap();
    let bytes = w.finish();
    let mut r = BinReader::new(&bytes);
    let back = read_vk_desc(&mut r).unwrap();
    assert!(r.is_empty());
    assert_eq!(back.digest(), desc.digest());

    let before = KernelContract { slbc: vec![3; 5], slrn: vec![4; 6], principal: 8, bounty: 9 };
    let moves = [
        KernelMove::Fund { principal: 1, bounty: 2 },
        KernelMove::Pay { lamports: 3 },
        KernelMove::Improve { slbc: vec![5; 7], slrn: vec![6; 8], certificate: vec![7; 9], finder: [8; 32] },
        KernelMove::Refund { lamports: 4 },
    ];
    for (action, payout) in moves.into_iter().zip([KernelPayout::Above, KernelPayout::Here([1, 2, 3, 4])].into_iter().cycle()) {
        let l = FloorLeg { ident: ident.clone(), leg: KernelLeg { terms: kernel, before: before.clone(), action, salt: [5, 6, 7, 8], payout, signature: Some([9; 64]) } };
        let mut w = BinWriter::new();
        write_claim_proof(&mut w, &Proof::KernelFloor(Box::new(l.clone()))).unwrap();
        let bytes = w.finish();
        let mut r = BinReader::new(&bytes);
        let Some(Proof::KernelFloor(back)) = read_claim_proof(&mut r) else { panic!("another proof") };
        assert!(r.is_empty());
        assert_eq!(*back, l);
    }
}
